--------------------- MODULE HummingbirdDrc20BridgeEscape ---------------------
\* Formal TLA+ specification for Option 2B: Height-Gated Peregrine L1 DRC-20
\* Bridge (V3), Hummingbird L2 Multi-Asset Supply-Cycling Ledger (V28),
\* asset_conservation_overflow Slashing, and C1 Disjoint Unilateral Escape Hatch.
\*
\* Cryptographic abstractions:
\* - ML-DSA-65 user signatures and BFT CommitQCs are abstracted as authenticated
\*   state transitions.
\* - Domain-separated BLAKE3 Merkle roots (assetWithdrawalRootHex and
\*   l2AssetStateRootHex) are abstracted as exact frozen finite maps / sets.
\* - This model verifies protocol accounting, custody isolation, supply cycling,
\*   slashing/refund, no-stranding cutoff bounds, and C1 disjoint escape-partition
\*   invariants; it does not prove Java, SQL, PostgreSQL, WASM, or BLAKE3
\*   implementation conformance.

EXTENDS Integers, FiniteSets, TLC

CONSTANTS
    Rollups,
    Users,
    Deposits,
    Settlements,
    Withdrawals,
    MaxSupply,
    MaxHeight,
    NoRollup,
    NoUser,
    NoSettlement,
    AssumeWatchtowerSlashesOverflow,
    EnableC1OverlapMutant,
    EnableEscapeCutoffLeqMutant,
    EnableCrossRollupMutant,
    EnableFeeOnTransferMutant,
    EnableSameHeightAnchorMutant

ASSUME /\ Rollups # {}
       /\ Users # {}
       /\ Deposits # {}
       /\ Settlements # {}
       /\ Withdrawals # {}
       /\ MaxSupply >= 1
       /\ MaxHeight >= 1
       /\ NoRollup \notin Rollups
       /\ NoUser \notin Users
       /\ NoSettlement \notin Settlements
       /\ AssumeWatchtowerSlashesOverflow \in BOOLEAN
       /\ EnableC1OverlapMutant \in BOOLEAN
       /\ EnableEscapeCutoffLeqMutant \in BOOLEAN
       /\ EnableCrossRollupMutant \in BOOLEAN
       /\ EnableFeeOnTransferMutant \in BOOLEAN
       /\ EnableSameHeightAnchorMutant \in BOOLEAN

RollupStatuses == {"ACTIVE", "ESCAPE_HATCH"}
SettlementStatuses == {"NONE", "PENDING", "FINALIZED", "SLASHED"}
WithdrawalStatuses == {"NONE", "ESCROWED", "CLAIMED", "REFUNDED"}

\* Sound symmetry group (sentinels NoRollup/NoUser/NoSettlement stay fixed)
SymmetryPerms ==
    Permutations(Rollups)
    \union Permutations(Users)
    \union Permutations(Deposits)
    \union Permutations(Settlements)
    \union Permutations(Withdrawals)

\* Sum of f[x] over a finite set S (commutative/associative integer sum -> symmetry-invariant)
RECURSIVE SumOver(_, _)
SumOver(S, f) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE y \in S : TRUE
         IN f[x] + SumOver(S \ {x}, f)

VARIABLES
    \* L1 consensus state (shared BRIDGE_DRC20_VAULT_ADDRESS across all rollups)
    l1Height,
    vaultBalance,
    rollupLocked,          \* [Rollups -> Int]
    rollupStatus,          \* [Rollups -> RollupStatuses]
    lastFinCoveredH,       \* [Rollups -> 0..MaxHeight]
    finStateSnap,          \* [Rollups -> [Users -> 0..(MaxSupply + 2)]]
    escapedState,          \* [Rollups -> [Users -> BOOLEAN]]
    pendingSettle,         \* [Rollups -> Settlements \union {NoSettlement}]
    pendCoveredH,          \* [Rollups -> 0..MaxHeight]
    pendStateSnap,         \* [Rollups -> [Users -> 0..(MaxSupply + 2)]]
    pendOverflowFraud,     \* [Rollups -> BOOLEAN]

    \* L1 deposit records (indexed by Deposits)
    depExists,             \* [Deposits -> BOOLEAN]
    depRollup,             \* [Deposits -> Rollups \union {NoRollup}]
    depUser,               \* [Deposits -> Users \union {NoUser}]
    depAmount,             \* [Deposits -> 0..2]
    depHeight,             \* [Deposits -> 0..MaxHeight]
    depCredited,           \* [Deposits -> BOOLEAN]
    depEscaped,            \* [Deposits -> BOOLEAN]

    \* L2 per-rollup multi-asset supply-cycling ledger (V28)
    l2Avail,               \* [Rollups -> [Users -> 0..MaxSupply]]
    l2Reserved,            \* [Rollups -> 0..MaxSupply]
    l2Withdrawn,           \* [Rollups -> 0..(MaxSupply + Cardinality(Withdrawals) + 2)]
    l2Minted,              \* [Rollups -> 0..(MaxSupply + Cardinality(Deposits) + 2)]
    maxCreditedH,          \* [Rollups -> 0..MaxHeight]

    \* Settlement & withdrawal lifecycles
    settleStatus,          \* [Settlements -> SettlementStatuses]
    settleRollup,          \* [Settlements -> Rollups \union {NoRollup}]
    wdStatus,              \* [Withdrawals -> WithdrawalStatuses]
    wdRollup,              \* [Withdrawals -> Rollups \union {NoRollup}]
    wdUser,                \* [Withdrawals -> Users \union {NoUser}]
    wdSettle,              \* [Withdrawals -> Settlements \union {NoSettlement}]
    wdAmount,              \* [Withdrawals -> 0..2]
    wdL1Claimed,           \* [Withdrawals -> BOOLEAN]
    wdInflatedClaim        \* [Withdrawals -> BOOLEAN]

vars == <<
    l1Height, vaultBalance, rollupLocked, rollupStatus, lastFinCoveredH,
    finStateSnap, escapedState, pendingSettle, pendCoveredH, pendStateSnap,
    pendOverflowFraud, depExists, depRollup, depUser, depAmount, depHeight,
    depCredited, depEscaped, l2Avail, l2Reserved, l2Withdrawn, l2Minted,
    maxCreditedH, settleStatus, settleRollup, wdStatus, wdRollup, wdUser,
    wdSettle, wdAmount, wdL1Claimed, wdInflatedClaim
>>

\* ---------------------------------------------------------------------------
\* Accounting Aggregators
\* ---------------------------------------------------------------------------

SumL2Avail(r) == SumOver(Users, l2Avail[r])

SumUncreditedDeposits(r) ==
    LET S == {d \in Deposits : depExists[d] /\ depRollup[d] = r /\ ~depCredited[d]}
    IN SumOver(S, depAmount)

SumEscrowedL2Withdrawals(r) ==
    LET S == {w \in Withdrawals : wdStatus[w] = "ESCROWED" /\ wdRollup[w] = r}
    IN SumOver(S, wdAmount)

SumClaimedL2Withdrawals(r) ==
    LET S == {w \in Withdrawals : wdStatus[w] = "CLAIMED" /\ wdRollup[w] = r}
    IN SumOver(S, wdAmount)

SumCreditedDeposits(r) ==
    LET D == {d \in Deposits : depExists[d] /\ depRollup[d] = r /\ depCredited[d]}
    IN SumOver(D, depAmount)

SumUnclaimedFinalizedWithdrawals(r) ==
    LET S == {w \in Withdrawals :
                wdRollup[w] = r
                /\ wdStatus[w] # "NONE"
                /\ wdStatus[w] # "REFUNDED"
                /\ settleStatus[wdSettle[w]] = "FINALIZED"
                /\ ~wdL1Claimed[w]}
    IN SumOver(S, wdAmount)

SumSettlementWithdrawals(r, s) ==
    LET S == {w \in Withdrawals :
                wdRollup[w] = r
                /\ wdStatus[w] = "ESCROWED"
                /\ wdSettle[w] = s}
    IN SumOver(S, wdAmount)

SumUnclaimedWithdrawalsAll(r) ==
    LET S == {w \in Withdrawals :
                wdRollup[w] = r
                /\ wdStatus[w] # "NONE"
                /\ wdStatus[w] # "REFUNDED"
                /\ ~wdL1Claimed[w]}
    IN SumOver(S, wdAmount)

SumUnescapedFinState(r) ==
    LET U == {u \in Users : ~escapedState[r][u]}
    IN SumOver(U, finStateSnap[r])

SumPendState(r) == SumOver(Users, pendStateSnap[r])

SumPostCutoffUnescapedDeposits(r, cutoffH) ==
    LET D == {d \in Deposits :
                depExists[d]
                /\ depRollup[d] = r
                /\ depHeight[d] > cutoffH
                /\ ~depEscaped[d]}
    IN SumOver(D, depAmount)

SumTotalDeposits(r) ==
    LET D == {d \in Deposits : depExists[d] /\ depRollup[d] = r}
    IN SumOver(D, depAmount)

\* Total remaining L1 liabilities for rollup r under finalized state + claims + post-cutoff deposits
FinalizedEscapeLiability(r) ==
    SumUnescapedFinState(r)
    + SumUnclaimedFinalizedWithdrawals(r)
    + SumPostCutoffUnescapedDeposits(r, lastFinCoveredH[r])

\* Total L1 liabilities that would become finalized if pending settlement s finalizes
PendingEscapeLiability(r) ==
    IF pendingSettle[r] = NoSettlement THEN 0
    ELSE SumPendState(r)
         + SumUnclaimedFinalizedWithdrawals(r)
         + SumSettlementWithdrawals(r, pendingSettle[r])
         + SumPostCutoffUnescapedDeposits(r, pendCoveredH[r])

\* ---------------------------------------------------------------------------
\* Type Invariant
\* ---------------------------------------------------------------------------

MaxVault == Cardinality(Deposits) * 2

TypeOK ==
    /\ l1Height \in 0..MaxHeight
    /\ vaultBalance \in (-2)..MaxVault
    /\ rollupLocked \in [Rollups -> (-2)..MaxVault]
    /\ rollupStatus \in [Rollups -> RollupStatuses]
    /\ lastFinCoveredH \in [Rollups -> 0..MaxHeight]
    /\ finStateSnap \in [Rollups -> [Users -> 0..(MaxSupply + 2)]]
    /\ escapedState \in [Rollups -> [Users -> BOOLEAN]]
    /\ pendingSettle \in [Rollups -> Settlements \union {NoSettlement}]
    /\ pendCoveredH \in [Rollups -> 0..MaxHeight]
    /\ pendStateSnap \in [Rollups -> [Users -> 0..(MaxSupply + 2)]]
    /\ pendOverflowFraud \in [Rollups -> BOOLEAN]
    /\ depExists \in [Deposits -> BOOLEAN]
    /\ depRollup \in [Deposits -> Rollups \union {NoRollup}]
    /\ depUser \in [Deposits -> Users \union {NoUser}]
    /\ depAmount \in [Deposits -> 0..2]
    /\ depHeight \in [Deposits -> 0..MaxHeight]
    /\ depCredited \in [Deposits -> BOOLEAN]
    /\ depEscaped \in [Deposits -> BOOLEAN]
    /\ l2Avail \in [Rollups -> [Users -> 0..MaxSupply]]
    /\ l2Reserved \in [Rollups -> 0..MaxSupply]
    /\ l2Withdrawn \in [Rollups -> 0..(MaxSupply + Cardinality(Withdrawals) + 2)]
    /\ l2Minted \in [Rollups -> 0..(MaxSupply + Cardinality(Deposits) + 2)]
    /\ maxCreditedH \in [Rollups -> 0..MaxHeight]
    /\ settleStatus \in [Settlements -> SettlementStatuses]
    /\ settleRollup \in [Settlements -> Rollups \union {NoRollup}]
    /\ wdStatus \in [Withdrawals -> WithdrawalStatuses]
    /\ wdRollup \in [Withdrawals -> Rollups \union {NoRollup}]
    /\ wdUser \in [Withdrawals -> Users \union {NoUser}]
    /\ wdSettle \in [Withdrawals -> Settlements \union {NoSettlement}]
    /\ wdAmount \in [Withdrawals -> 0..2]
    /\ wdL1Claimed \in [Withdrawals -> BOOLEAN]
    /\ wdInflatedClaim \in [Withdrawals -> BOOLEAN]

\* ---------------------------------------------------------------------------
\* Initial State
\* ---------------------------------------------------------------------------

Init ==
    /\ l1Height = 0
    /\ vaultBalance = 0
    /\ rollupLocked = [r \in Rollups |-> 0]
    /\ rollupStatus = [r \in Rollups |-> "ACTIVE"]
    /\ lastFinCoveredH = [r \in Rollups |-> 0]
    /\ finStateSnap = [r \in Rollups |-> [u \in Users |-> 0]]
    /\ escapedState = [r \in Rollups |-> [u \in Users |-> FALSE]]
    /\ pendingSettle = [r \in Rollups |-> NoSettlement]
    /\ pendCoveredH = [r \in Rollups |-> 0]
    /\ pendStateSnap = [r \in Rollups |-> [u \in Users |-> 0]]
    /\ pendOverflowFraud = [r \in Rollups |-> FALSE]
    /\ depExists = [d \in Deposits |-> FALSE]
    /\ depRollup = [d \in Deposits |-> NoRollup]
    /\ depUser = [d \in Deposits |-> NoUser]
    /\ depAmount = [d \in Deposits |-> 0]
    /\ depHeight = [d \in Deposits |-> 0]
    /\ depCredited = [d \in Deposits |-> FALSE]
    /\ depEscaped = [d \in Deposits |-> FALSE]
    /\ l2Avail = [r \in Rollups |-> [u \in Users |-> 0]]
    /\ l2Reserved = [r \in Rollups |-> 0]
    /\ l2Withdrawn = [r \in Rollups |-> 0]
    /\ l2Minted = [r \in Rollups |-> 0]
    /\ maxCreditedH = [r \in Rollups |-> 0]
    /\ settleStatus = [s \in Settlements |-> "NONE"]
    /\ settleRollup = [s \in Settlements |-> NoRollup]
    /\ wdStatus = [w \in Withdrawals |-> "NONE"]
    /\ wdRollup = [w \in Withdrawals |-> NoRollup]
    /\ wdUser = [w \in Withdrawals |-> NoUser]
    /\ wdSettle = [w \in Withdrawals |-> NoSettlement]
    /\ wdAmount = [w \in Withdrawals |-> 0]
    /\ wdL1Claimed = [w \in Withdrawals |-> FALSE]
    /\ wdInflatedClaim = [w \in Withdrawals |-> FALSE]

\* ---------------------------------------------------------------------------
\* Transitions
\* ---------------------------------------------------------------------------

\* T1: Advance L1 block height monotonically
AdvanceL1Height ==
    /\ l1Height < MaxHeight
    /\ l1Height' = l1Height + 1
    /\ UNCHANGED <<
        vaultBalance, rollupLocked, rollupStatus, lastFinCoveredH,
        finStateSnap, escapedState, pendingSettle, pendCoveredH, pendStateSnap,
        pendOverflowFraud, depExists, depRollup, depUser, depAmount, depHeight,
        depCredited, depEscaped, l2Avail, l2Reserved, l2Withdrawn, l2Minted,
        maxCreditedH, settleStatus, settleRollup, wdStatus, wdRollup, wdUser,
        wdSettle, wdAmount, wdL1Claimed, wdInflatedClaim
       >>

\* T2: Honest L1 DRC-20 deposit (exact pre/post balance_of delta == 1)
L1Deposit(r, d, u) ==
    /\ rollupStatus[r] = "ACTIVE"
    /\ l1Height >= 1
    /\ ~depExists[d]
    /\ depExists' = [depExists EXCEPT ![d] = TRUE]
    /\ depRollup' = [depRollup EXCEPT ![d] = r]
    /\ depUser' = [depUser EXCEPT ![d] = u]
    /\ depAmount' = [depAmount EXCEPT ![d] = 1]
    /\ depHeight' = [depHeight EXCEPT ![d] = l1Height]
    /\ depCredited' = [depCredited EXCEPT ![d] = FALSE]
    /\ depEscaped' = [depEscaped EXCEPT ![d] = FALSE]
    /\ vaultBalance' = vaultBalance + 1
    /\ rollupLocked' = [rollupLocked EXCEPT ![r] = @ + 1]
    /\ UNCHANGED <<
        l1Height, rollupStatus, lastFinCoveredH, finStateSnap, escapedState,
        pendingSettle, pendCoveredH, pendStateSnap, pendOverflowFraud,
        l2Avail, l2Reserved, l2Withdrawn, l2Minted, maxCreditedH,
        settleStatus, settleRollup, wdStatus, wdRollup, wdUser, wdSettle,
        wdAmount, wdL1Claimed, wdInflatedClaim
       >>

\* T3: Hostile fee-on-transfer DRC-20 deposit (nominal 2, vault delta only 1).
\* Honest protocol reverts atomically via exact pre/post balance_of delta check.
\* FeeOnTransferMutant skips the delta check and credits rollupLocked += 2.
HostileFeeOnTransferDeposit(r, d, u) ==
    /\ rollupStatus[r] = "ACTIVE"
    /\ l1Height >= 1
    /\ ~depExists[d]
    /\ IF ~EnableFeeOnTransferMutant THEN
           UNCHANGED vars
       ELSE
           /\ depExists' = [depExists EXCEPT ![d] = TRUE]
           /\ depRollup' = [depRollup EXCEPT ![d] = r]
           /\ depUser' = [depUser EXCEPT ![d] = u]
           /\ depAmount' = [depAmount EXCEPT ![d] = 2]
           /\ depHeight' = [depHeight EXCEPT ![d] = l1Height]
           /\ depCredited' = [depCredited EXCEPT ![d] = FALSE]
           /\ depEscaped' = [depEscaped EXCEPT ![d] = FALSE]
           /\ vaultBalance' = vaultBalance + 1
           /\ rollupLocked' = [rollupLocked EXCEPT ![r] = @ + 2]
           /\ UNCHANGED <<
                l1Height, rollupStatus, lastFinCoveredH, finStateSnap, escapedState,
                pendingSettle, pendCoveredH, pendStateSnap, pendOverflowFraud,
                l2Avail, l2Reserved, l2Withdrawn, l2Minted, maxCreditedH,
                settleStatus, settleRollup, wdStatus, wdRollup, wdUser, wdSettle,
                wdAmount, wdL1Claimed, wdInflatedClaim
              >>

\* T4: L2 relayer CommitQC-verified deposit credit (bridge_mint, supply-cycling bounded)
L2CreditDeposit(d) ==
    LET r == depRollup[d]
        u == depUser[d]
        amt == depAmount[d]
    IN
    /\ depExists[d]
    /\ ~depCredited[d]
    /\ ~depEscaped[d]
    /\ rollupStatus[r] = "ACTIVE"
    /\ SumL2Avail(r) + l2Reserved[r] + amt <= MaxSupply
    /\ depHeight[d] >= maxCreditedH[r]
    /\ depCredited' = [depCredited EXCEPT ![d] = TRUE]
    /\ l2Avail' = [l2Avail EXCEPT ![r][u] = @ + amt]
    /\ l2Minted' = [l2Minted EXCEPT ![r] = @ + amt]
    /\ maxCreditedH' = [maxCreditedH EXCEPT ![r] = IF depHeight[d] > @ THEN depHeight[d] ELSE @]
    /\ UNCHANGED <<
        l1Height, vaultBalance, rollupLocked, rollupStatus, lastFinCoveredH,
        finStateSnap, escapedState, pendingSettle, pendCoveredH, pendStateSnap,
        pendOverflowFraud, depExists, depRollup, depUser, depAmount, depHeight,
        depEscaped, l2Reserved, l2Withdrawn, settleStatus, settleRollup,
        wdStatus, wdRollup, wdUser, wdSettle, wdAmount, wdL1Claimed, wdInflatedClaim
       >>

\* T5: L2 fixed-schema multi-asset transfer (0-fee DRC-20 transfer conserving SumL2Avail)
L2Transfer(r, u1, u2) ==
    /\ rollupStatus[r] = "ACTIVE"
    /\ u1 # u2
    /\ l2Avail[r][u1] >= 1
    /\ l2Avail' = [l2Avail EXCEPT ![r][u1] = @ - 1, ![r][u2] = @ + 1]
    /\ UNCHANGED <<
        l1Height, vaultBalance, rollupLocked, rollupStatus, lastFinCoveredH,
        finStateSnap, escapedState, pendingSettle, pendCoveredH, pendStateSnap,
        pendOverflowFraud, depExists, depRollup, depUser, depAmount, depHeight,
        depCredited, depEscaped, l2Reserved, l2Withdrawn, l2Minted, maxCreditedH,
        settleStatus, settleRollup, wdStatus, wdRollup, wdUser, wdSettle,
        wdAmount, wdL1Claimed, wdInflatedClaim
       >>

\* T6: L2 user-signed withdrawal escrow (available -> reserved, blocked if settlement already anchored)
L2WithdrawEscrow(r, w, u, s) ==
    /\ rollupStatus[r] = "ACTIVE"
    /\ wdStatus[w] = "NONE"
    /\ settleStatus[s] = "NONE"
    /\ \A w2 \in Withdrawals : (wdStatus[w2] # "NONE" /\ wdSettle[w2] = s) => wdRollup[w2] = r
    /\ l2Avail[r][u] >= 1
    /\ l2Avail' = [l2Avail EXCEPT ![r][u] = @ - 1]
    /\ l2Reserved' = [l2Reserved EXCEPT ![r] = @ + 1]
    /\ wdStatus' = [wdStatus EXCEPT ![w] = "ESCROWED"]
    /\ wdRollup' = [wdRollup EXCEPT ![w] = r]
    /\ wdUser' = [wdUser EXCEPT ![w] = u]
    /\ wdSettle' = [wdSettle EXCEPT ![w] = s]
    /\ wdAmount' = [wdAmount EXCEPT ![w] = 1]
    /\ wdL1Claimed' = [wdL1Claimed EXCEPT ![w] = FALSE]
    /\ wdInflatedClaim' = [wdInflatedClaim EXCEPT ![w] = FALSE]
    /\ UNCHANGED <<
        l1Height, vaultBalance, rollupLocked, rollupStatus, lastFinCoveredH,
        finStateSnap, escapedState, pendingSettle, pendCoveredH, pendStateSnap,
        pendOverflowFraud, depExists, depRollup, depUser, depAmount, depHeight,
        depCredited, depEscaped, l2Withdrawn, l2Minted, maxCreditedH,
        settleStatus, settleRollup
       >>

\* T7: Honest V3 Settlement Anchor (seals s, snapshots l2Avail excluding ESCROWED withdrawals).
\* C1OverlapMutant erroneously adds finalized-unclaimed withdrawals back into pendStateSnap.
\* SameHeightAnchorMutant erroneously allows covH <= l1Height instead of covH < l1Height.
AnchorV3(r, s) ==
    LET covH == maxCreditedH[r]
        c1Snap == [u \in Users |->
            IF ~EnableC1OverlapMutant THEN l2Avail[r][u]
            ELSE l2Avail[r][u] + SumOver(
                {w \in Withdrawals :
                    wdRollup[w] = r /\ wdUser[w] = u
                    /\ wdStatus[w] = "ESCROWED"
                    /\ settleStatus[wdSettle[w]] = "FINALIZED"
                    /\ ~wdL1Claimed[w]},
                wdAmount)]
    IN
    /\ rollupStatus[r] = "ACTIVE"
    /\ pendingSettle[r] = NoSettlement
    /\ settleStatus[s] = "NONE"
    /\ covH >= lastFinCoveredH[r]
    /\ IF ~EnableSameHeightAnchorMutant
       THEN (covH = 0 \/ covH < l1Height)
       ELSE covH <= l1Height
    \* All deposits at or below covH must have been credited on L2 before anchoring
    /\ \A d \in Deposits : (depExists[d] /\ depRollup[d] = r /\ depHeight[d] <= covH) => depCredited[d]
    \* No withdrawals from another rollup bound to s
    /\ \A w \in Withdrawals : (wdStatus[w] # "NONE" /\ wdSettle[w] = s) => wdRollup[w] = r
    /\ pendingSettle' = [pendingSettle EXCEPT ![r] = s]
    /\ pendCoveredH' = [pendCoveredH EXCEPT ![r] = covH]
    /\ pendStateSnap' = [pendStateSnap EXCEPT ![r] = c1Snap]
    /\ pendOverflowFraud' = [pendOverflowFraud EXCEPT ![r] = FALSE]
    /\ settleStatus' = [settleStatus EXCEPT ![s] = "PENDING"]
    /\ settleRollup' = [settleRollup EXCEPT ![s] = r]
    /\ UNCHANGED <<
        l1Height, vaultBalance, rollupLocked, rollupStatus, lastFinCoveredH,
        finStateSnap, escapedState, depExists, depRollup, depUser, depAmount,
        depHeight, depCredited, depEscaped, l2Avail, l2Reserved, l2Withdrawn,
        l2Minted, maxCreditedH, wdStatus, wdRollup, wdUser, wdSettle, wdAmount,
        wdL1Claimed, wdInflatedClaim
       >>

\* T8: Byzantine sequencer anchors an asset_conservation_overflow fraudulent root
\* claiming 2 units (> rollupLocked[r] = 1). Watchtower can slash via SlashOverflow;
\* when AssumeWatchtowerSlashesOverflow = FALSE, FinalizeV2 can finalize it unchallenged
\* to test watchtower-free cross-rollup custody isolation.
AnchorV3Overflow(r, s, w) ==
    /\ rollupStatus[r] = "ACTIVE"
    /\ pendingSettle[r] = NoSettlement
    /\ settleStatus[s] = "NONE"
    /\ wdStatus[w] = "ESCROWED"
    /\ wdRollup[w] = r
    /\ wdSettle[w] = s
    /\ \A w2 \in Withdrawals : (wdStatus[w2] # "NONE" /\ wdSettle[w2] = s) => wdRollup[w2] = r
    /\ rollupLocked[r] = 1
    /\ pendingSettle' = [pendingSettle EXCEPT ![r] = s]
    /\ pendCoveredH' = [pendCoveredH EXCEPT ![r] = lastFinCoveredH[r]]
    /\ pendStateSnap' = [pendStateSnap EXCEPT ![r] = [u \in Users |-> 0]]
    /\ pendOverflowFraud' = [pendOverflowFraud EXCEPT ![r] = TRUE]
    /\ settleStatus' = [settleStatus EXCEPT ![s] = "PENDING"]
    /\ settleRollup' = [settleRollup EXCEPT ![s] = r]
    /\ wdInflatedClaim' = [wdInflatedClaim EXCEPT ![w] = TRUE]
    /\ UNCHANGED <<
        l1Height, vaultBalance, rollupLocked, rollupStatus, lastFinCoveredH,
        finStateSnap, escapedState, depExists, depRollup, depUser, depAmount,
        depHeight, depCredited, depEscaped, l2Avail, l2Reserved, l2Withdrawn,
        l2Minted, maxCreditedH, wdStatus, wdRollup, wdUser, wdSettle, wdAmount,
        wdL1Claimed
       >>

\* T9: Watchtower slashes pending overflow settlement (asset_conservation_overflow)
SlashOverflow(r) ==
    LET s == pendingSettle[r]
    IN
    /\ s # NoSettlement
    /\ pendOverflowFraud[r]
    /\ settleStatus[s] = "PENDING"
    /\ settleStatus' = [settleStatus EXCEPT ![s] = "SLASHED"]
    /\ pendingSettle' = [pendingSettle EXCEPT ![r] = NoSettlement]
    /\ pendOverflowFraud' = [pendOverflowFraud EXCEPT ![r] = FALSE]
    /\ pendCoveredH' = [pendCoveredH EXCEPT ![r] = 0]
    /\ pendStateSnap' = [pendStateSnap EXCEPT ![r] = [u \in Users |-> 0]]
    /\ wdInflatedClaim' = [w \in Withdrawals |-> IF wdSettle[w] = s THEN FALSE ELSE wdInflatedClaim[w]]
    /\ UNCHANGED <<
        l1Height, vaultBalance, rollupLocked, rollupStatus, lastFinCoveredH,
        finStateSnap, escapedState, depExists, depRollup, depUser,
        depAmount, depHeight, depCredited, depEscaped, l2Avail, l2Reserved,
        l2Withdrawn, l2Minted, maxCreditedH, settleRollup, wdStatus, wdRollup,
        wdUser, wdSettle, wdAmount, wdL1Claimed
       >>

\* T10: L2 relayer refunds ESCROWED withdrawal of a SLASHED settlement (reserved -> available)
L2RefundSlashed(w) ==
    LET r == wdRollup[w]
        u == wdUser[w]
        amt == wdAmount[w]
    IN
    /\ wdStatus[w] = "ESCROWED"
    /\ settleStatus[wdSettle[w]] = "SLASHED"
    /\ ~wdL1Claimed[w]
    /\ wdStatus' = [wdStatus EXCEPT ![w] = "REFUNDED"]
    /\ wdInflatedClaim' = [wdInflatedClaim EXCEPT ![w] = FALSE]
    /\ l2Reserved' = [l2Reserved EXCEPT ![r] = @ - amt]
    /\ l2Avail' = [l2Avail EXCEPT ![r][u] = @ + amt]
    /\ UNCHANGED <<
        l1Height, vaultBalance, rollupLocked, rollupStatus, lastFinCoveredH,
        finStateSnap, escapedState, pendingSettle, pendCoveredH, pendStateSnap,
        pendOverflowFraud, depExists, depRollup, depUser, depAmount, depHeight,
        depCredited, depEscaped, l2Withdrawn, l2Minted, maxCreditedH,
        settleStatus, settleRollup, wdRollup, wdUser, wdSettle, wdAmount,
        wdL1Claimed
       >>

\* T11: Finalize pending settlement after challenge window.
\* Controlled solely by AssumeWatchtowerSlashesOverflow (never coupled to EnableCrossRollupMutant).
FinalizeV2(r) ==
    LET s == pendingSettle[r]
    IN
    /\ rollupStatus[r] = "ACTIVE"
    /\ s # NoSettlement
    /\ settleStatus[s] = "PENDING"
    /\ (~pendOverflowFraud[r] \/ ~AssumeWatchtowerSlashesOverflow)
    /\ settleStatus' = [settleStatus EXCEPT ![s] = "FINALIZED"]
    /\ pendingSettle' = [pendingSettle EXCEPT ![r] = NoSettlement]
    /\ pendOverflowFraud' = [pendOverflowFraud EXCEPT ![r] = FALSE]
    /\ pendCoveredH' = [pendCoveredH EXCEPT ![r] = 0]
    /\ pendStateSnap' = [pendStateSnap EXCEPT ![r] = [u \in Users |-> 0]]
    /\ lastFinCoveredH' = [lastFinCoveredH EXCEPT ![r] = pendCoveredH[r]]
    /\ finStateSnap' = [finStateSnap EXCEPT ![r] = pendStateSnap[r]]
    /\ UNCHANGED <<
        l1Height, vaultBalance, rollupLocked, rollupStatus, escapedState,
        depExists, depRollup, depUser, depAmount,
        depHeight, depCredited, depEscaped, l2Avail, l2Reserved, l2Withdrawn,
        l2Minted, maxCreditedH, settleRollup, wdStatus, wdRollup, wdUser,
        wdSettle, wdAmount, wdL1Claimed, wdInflatedClaim
       >>

\* T12: Claim finalized DRC-20 withdrawal on L1 (allowed in ACTIVE or ESCAPE_HATCH).
\* Honest L1 enforces rollupLocked[r] >= payAmt; CrossRollupMutant checks only vaultBalance >= payAmt.
ClaimWithdrawalV3(w) ==
    LET r == wdRollup[w]
        payAmt == IF wdInflatedClaim[w] THEN 2 ELSE wdAmount[w]
    IN
    /\ wdStatus[w] # "NONE"
    /\ wdStatus[w] # "REFUNDED"
    /\ settleStatus[wdSettle[w]] = "FINALIZED"
    /\ ~wdL1Claimed[w]
    /\ IF ~EnableCrossRollupMutant
       THEN rollupLocked[r] >= payAmt /\ vaultBalance >= payAmt
       ELSE vaultBalance >= payAmt
    /\ wdL1Claimed' = [wdL1Claimed EXCEPT ![w] = TRUE]
    /\ rollupLocked' = [rollupLocked EXCEPT ![r] = @ - payAmt]
    /\ vaultBalance' = vaultBalance - payAmt
    /\ UNCHANGED <<
        l1Height, rollupStatus, lastFinCoveredH, finStateSnap, escapedState,
        pendingSettle, pendCoveredH, pendStateSnap, pendOverflowFraud,
        depExists, depRollup, depUser, depAmount, depHeight, depCredited,
        depEscaped, l2Avail, l2Reserved, l2Withdrawn, l2Minted, maxCreditedH,
        settleStatus, settleRollup, wdStatus, wdRollup, wdUser, wdSettle,
        wdAmount, wdInflatedClaim
       >>

\* T13: L2 relayer confirms L1 withdrawal claim (ESCROWED -> CLAIMED, total_reserved -> total_withdrawn)
L2ConfirmClaim(w) ==
    LET r == wdRollup[w]
        amt == wdAmount[w]
    IN
    /\ wdStatus[w] = "ESCROWED"
    /\ wdL1Claimed[w]
    /\ wdStatus' = [wdStatus EXCEPT ![w] = "CLAIMED"]
    /\ l2Reserved' = [l2Reserved EXCEPT ![r] = @ - amt]
    /\ l2Withdrawn' = [l2Withdrawn EXCEPT ![r] = @ + amt]
    /\ UNCHANGED <<
        l1Height, vaultBalance, rollupLocked, rollupStatus, lastFinCoveredH,
        finStateSnap, escapedState, pendingSettle, pendCoveredH, pendStateSnap,
        pendOverflowFraud, depExists, depRollup, depUser, depAmount, depHeight,
        depCredited, depEscaped, l2Avail, l2Minted, maxCreditedH,
        settleStatus, settleRollup, wdRollup, wdUser, wdSettle, wdAmount,
        wdL1Claimed, wdInflatedClaim
       >>

\* T14: Freeze rollup into ESCAPE_HATCH after dead-sequencer forced-exit timeout
FreezeEscapeHatch(r) ==
    LET s == pendingSettle[r]
    IN
    /\ rollupStatus[r] = "ACTIVE"
    /\ rollupStatus' = [rollupStatus EXCEPT ![r] = "ESCAPE_HATCH"]
    /\ pendingSettle' = [pendingSettle EXCEPT ![r] = NoSettlement]
    /\ pendOverflowFraud' = [pendOverflowFraud EXCEPT ![r] = FALSE]
    /\ pendCoveredH' = [pendCoveredH EXCEPT ![r] = 0]
    /\ pendStateSnap' = [pendStateSnap EXCEPT ![r] = [u \in Users |-> 0]]
    /\ settleStatus' = IF s # NoSettlement THEN [settleStatus EXCEPT ![s] = "SLASHED"] ELSE settleStatus
    /\ wdInflatedClaim' = IF s # NoSettlement
                          THEN [w \in Withdrawals |-> IF wdSettle[w] = s THEN FALSE ELSE wdInflatedClaim[w]]
                          ELSE wdInflatedClaim
    /\ UNCHANGED <<
        l1Height, vaultBalance, rollupLocked, lastFinCoveredH, finStateSnap,
        escapedState, depExists, depRollup, depUser,
        depAmount, depHeight, depCredited, depEscaped, l2Avail, l2Reserved,
        l2Withdrawn, l2Minted, maxCreditedH, settleRollup, wdStatus, wdRollup,
        wdUser, wdSettle, wdAmount, wdL1Claimed
       >>

\* T15: Unilateral escape_state_v3 against lastFinalizedL2AssetStateRoot
\* Calls debitRollupDrc20EscrowAndPayout on L1 (enforces rollupLocked[r] >= amt).
EscapeStateV3(r, u) ==
    LET amt == finStateSnap[r][u]
    IN
    /\ rollupStatus[r] = "ESCAPE_HATCH"
    /\ ~escapedState[r][u]
    /\ amt > 0
    /\ IF ~EnableCrossRollupMutant
       THEN rollupLocked[r] >= amt /\ vaultBalance >= amt
       ELSE vaultBalance >= amt
    /\ escapedState' = [escapedState EXCEPT ![r][u] = TRUE]
    /\ rollupLocked' = [rollupLocked EXCEPT ![r] = @ - amt]
    /\ vaultBalance' = vaultBalance - amt
    /\ UNCHANGED <<
        l1Height, rollupStatus, lastFinCoveredH, finStateSnap, pendingSettle,
        pendCoveredH, pendStateSnap, pendOverflowFraud, depExists, depRollup,
        depUser, depAmount, depHeight, depCredited, depEscaped, l2Avail,
        l2Reserved, l2Withdrawn, l2Minted, maxCreditedH, settleStatus,
        settleRollup, wdStatus, wdRollup, wdUser, wdSettle, wdAmount,
        wdL1Claimed, wdInflatedClaim
       >>

\* T16: Unilateral escape_deposit_v3 for post-cutoff deposits (height > lastFinCoveredH[r]).
\* Calls debitRollupDrc20EscrowAndPayout on L1 (enforces rollupLocked[r] >= amt).
\* EscapeCutoffLeqMutant erroneously uses >= instead of >.
EscapeDepositV3(d) ==
    LET r == depRollup[d]
        amt == depAmount[d]
        eligible == IF ~EnableEscapeCutoffLeqMutant
                    THEN depHeight[d] > lastFinCoveredH[r]
                    ELSE depHeight[d] >= lastFinCoveredH[r]
    IN
    /\ depExists[d]
    /\ rollupStatus[r] = "ESCAPE_HATCH"
    /\ ~depEscaped[d]
    /\ eligible
    /\ IF ~EnableCrossRollupMutant
       THEN rollupLocked[r] >= amt /\ vaultBalance >= amt
       ELSE vaultBalance >= amt
    /\ depEscaped' = [depEscaped EXCEPT ![d] = TRUE]
    /\ rollupLocked' = [rollupLocked EXCEPT ![r] = @ - amt]
    /\ vaultBalance' = vaultBalance - amt
    /\ UNCHANGED <<
        l1Height, rollupStatus, lastFinCoveredH, finStateSnap, escapedState,
        pendingSettle, pendCoveredH, pendStateSnap, pendOverflowFraud,
        depExists, depRollup, depUser, depAmount, depHeight, depCredited,
        l2Avail, l2Reserved, l2Withdrawn, l2Minted, maxCreditedH,
        settleStatus, settleRollup, wdStatus, wdRollup, wdUser, wdSettle,
        wdAmount, wdL1Claimed, wdInflatedClaim
       >>

Next ==
    \/ AdvanceL1Height
    \/ \E r \in Rollups, d \in Deposits, u \in Users : L1Deposit(r, d, u)
    \/ \E r \in Rollups, d \in Deposits, u \in Users : HostileFeeOnTransferDeposit(r, d, u)
    \/ \E d \in Deposits : L2CreditDeposit(d)
    \/ \E r \in Rollups, u1, u2 \in Users : L2Transfer(r, u1, u2)
    \/ \E r \in Rollups, w \in Withdrawals, u \in Users, s \in Settlements : L2WithdrawEscrow(r, w, u, s)
    \/ \E r \in Rollups, s \in Settlements : AnchorV3(r, s)
    \/ \E r \in Rollups, s \in Settlements, w \in Withdrawals : AnchorV3Overflow(r, s, w)
    \/ \E r \in Rollups : SlashOverflow(r)
    \/ \E w \in Withdrawals : L2RefundSlashed(w)
    \/ \E r \in Rollups : FinalizeV2(r)
    \/ \E w \in Withdrawals : ClaimWithdrawalV3(w)
    \/ \E w \in Withdrawals : L2ConfirmClaim(w)
    \/ \E r \in Rollups : FreezeEscapeHatch(r)
    \/ \E r \in Rollups, u \in Users : EscapeStateV3(r, u)
    \/ \E d \in Deposits : EscapeDepositV3(d)

Stop == UNCHANGED vars

\* ---------------------------------------------------------------------------
\* Core Safety Properties
\* ---------------------------------------------------------------------------

\* S1: Global DRC-20 vault balance equals exact sum of per-rollup custodies and is non-negative
VaultSolvency ==
    /\ vaultBalance >= 0
    /\ vaultBalance = SumOver(Rollups, rollupLocked)

\* S2: Strict per-rollup custody isolation (no rollup can ever go negative or drain a sibling rollup)
CrossRollupAssetIsolation ==
    \A r \in Rollups :
        /\ rollupLocked[r] >= 0
        /\ rollupLocked[r] <= SumTotalDeposits(r)

\* S3: L2 V28 fixed-schema supply-cycling conservation (allows l2Minted > MaxSupply across cycles)
L2SupplyCyclingConservation ==
    \A r \in Rollups :
        /\ SumL2Avail(r) + l2Reserved[r] + l2Withdrawn[r] = l2Minted[r]
        /\ SumL2Avail(r) + l2Reserved[r] <= MaxSupply
        /\ l2Reserved[r] = SumEscrowedL2Withdrawals(r)
        /\ l2Withdrawn[r] = SumClaimedL2Withdrawals(r)
        /\ l2Minted[r] = SumCreditedDeposits(r)

\* S4: C1 Disjoint Escape Partition solvency
FinalizedEscapeSolvency ==
    \A r \in Rollups : FinalizedEscapeLiability(r) <= rollupLocked[r]

\* S5: No deposit at or below lastFinCoveredH can be uncredited (prevents post-anchor stranding)
NoStrandedPostAnchorDeposit ==
    \A d \in Deposits :
        (depExists[d] /\ depHeight[d] <= lastFinCoveredH[depRollup[d]]) => depCredited[d]

SafetyInvariant ==
    /\ TypeOK
    /\ VaultSolvency
    /\ CrossRollupAssetIsolation
    /\ L2SupplyCyclingConservation
    /\ FinalizedEscapeSolvency
    /\ NoStrandedPostAnchorDeposit

\* ---------------------------------------------------------------------------
\* Strengthened Inductive Invariant (Init => IndInv, IndInv /\ Next => IndInv')
\* ---------------------------------------------------------------------------

ActiveL2CustodyConservation ==
    \A r \in Rollups :
        rollupStatus[r] = "ACTIVE" =>
            rollupLocked[r] = SumL2Avail(r) + SumUnclaimedWithdrawalsAll(r) + SumUncreditedDeposits(r)

PendingEscapeSolvency ==
    \A r \in Rollups :
        (pendingSettle[r] # NoSettlement /\ ~pendOverflowFraud[r]) =>
            PendingEscapeLiability(r) <= rollupLocked[r]

CutoffAndEscapesConsistency ==
    \A r \in Rollups :
        /\ (lastFinCoveredH[r] = 0 \/ lastFinCoveredH[r] < l1Height)
        /\ maxCreditedH[r] <= l1Height
        /\ SumOver(Users, finStateSnap[r]) <= MaxSupply
        /\ SumOver(Users, pendStateSnap[r]) <= MaxSupply
        /\ (rollupStatus[r] = "ACTIVE" =>
                /\ \A u \in Users : ~escapedState[r][u]
                /\ \A d \in Deposits : (depExists[d] /\ depRollup[d] = r) => ~depEscaped[d])
        /\ (pendingSettle[r] # NoSettlement =>
                /\ rollupStatus[r] = "ACTIVE"
                /\ settleStatus[pendingSettle[r]] = "PENDING"
                /\ settleRollup[pendingSettle[r]] = r
                /\ (pendCoveredH[r] = 0 \/ pendCoveredH[r] < l1Height)
                /\ pendCoveredH[r] >= lastFinCoveredH[r]
                /\ \A d \in Deposits :
                    (depExists[d] /\ depRollup[d] = r /\ depHeight[d] <= pendCoveredH[r]) => depCredited[d])
        /\ (pendingSettle[r] = NoSettlement =>
                /\ ~pendOverflowFraud[r]
                /\ pendCoveredH[r] = 0
                /\ \A u \in Users : pendStateSnap[r][u] = 0)
        /\ (pendOverflowFraud[r] =>
                /\ pendingSettle[r] # NoSettlement
                /\ pendCoveredH[r] = lastFinCoveredH[r]
                /\ \A u \in Users : pendStateSnap[r][u] = 0)
        /\ (rollupStatus[r] = "ESCAPE_HATCH" =>
                /\ pendingSettle[r] = NoSettlement
                /\ ~pendOverflowFraud[r])

DepositAndWithdrawalConsistency ==
    /\ \A d \in Deposits :
        IF ~depExists[d] THEN
            /\ depRollup[d] = NoRollup
            /\ depUser[d] = NoUser
            /\ depAmount[d] = 0
            /\ depHeight[d] = 0
            /\ ~depCredited[d]
            /\ ~depEscaped[d]
        ELSE
            /\ depRollup[d] \in Rollups
            /\ depUser[d] \in Users
            /\ depAmount[d] = 1
            /\ depHeight[d] >= 1
            /\ depHeight[d] <= l1Height
            /\ (depCredited[d] => depHeight[d] <= maxCreditedH[depRollup[d]])
            /\ (depEscaped[d] =>
                    /\ rollupStatus[depRollup[d]] = "ESCAPE_HATCH"
                    /\ depHeight[d] > lastFinCoveredH[depRollup[d]])
    /\ \A s \in Settlements :
        /\ (settleStatus[s] = "NONE") => settleRollup[s] = NoRollup
        /\ (settleStatus[s] # "NONE") => settleRollup[s] \in Rollups
        /\ (settleStatus[s] = "PENDING") <=> (settleRollup[s] \in Rollups /\ pendingSettle[settleRollup[s]] = s)
    /\ \A w1, w2 \in Withdrawals :
        (wdStatus[w1] # "NONE" /\ wdStatus[w2] # "NONE" /\ wdSettle[w1] = wdSettle[w2]) => wdRollup[w1] = wdRollup[w2]
    /\ \A w \in Withdrawals :
        IF wdStatus[w] = "NONE" THEN
            /\ wdRollup[w] = NoRollup
            /\ wdUser[w] = NoUser
            /\ wdSettle[w] = NoSettlement
            /\ wdAmount[w] = 0
            /\ ~wdL1Claimed[w]
            /\ ~wdInflatedClaim[w]
        ELSE
            /\ wdRollup[w] \in Rollups
            /\ wdUser[w] \in Users
            /\ wdSettle[w] \in Settlements
            /\ wdAmount[w] = 1
            /\ (settleStatus[wdSettle[w]] # "NONE" => settleRollup[wdSettle[w]] = wdRollup[w])
            /\ (wdStatus[w] = "CLAIMED" => wdL1Claimed[w])
            /\ (wdStatus[w] = "REFUNDED" =>
                    /\ ~wdL1Claimed[w]
                    /\ ~wdInflatedClaim[w]
                    /\ settleStatus[wdSettle[w]] = "SLASHED")
            /\ (wdL1Claimed[w] => settleStatus[wdSettle[w]] = "FINALIZED")
            /\ (wdInflatedClaim[w] =>
                    /\ settleStatus[wdSettle[w]] = "PENDING"
                    /\ pendingSettle[wdRollup[w]] = wdSettle[w]
                    /\ pendOverflowFraud[wdRollup[w]])

IndInv ==
    /\ SafetyInvariant
    /\ ActiveL2CustodyConservation
    /\ PendingEscapeSolvency
    /\ CutoffAndEscapesConsistency
    /\ DepositAndWithdrawalConsistency

\* ---------------------------------------------------------------------------
\* Constructively Factored Exhaustive Inductive Consecution Init
\* ---------------------------------------------------------------------------
\* Logically equivalent to TypeOK /\ IndInv: functional equalities forced by
\* IndInv are substituted directly so TLC avoids enumerating dead tuples.

\* Exact Cartesian function builder: { f \in [S -> UNION {M[x] : x \in S}] : \A x \in S : f[x] \in M[x] }
\* Generates ONLY valid per-key ranges without enumerating dead tuples.
RECURSIVE FuncsFromMap(_, _)
FuncsFromMap(S, M) ==
    IF S = {} THEN {[x \in {} |-> 0]}
    ELSE LET x == CHOOSE y \in S : TRUE
             rest == FuncsFromMap(S \ {x}, M)
         IN UNION {{[y \in S |-> IF y = x THEN v ELSE f[y]] : f \in rest} : v \in M[x]}

ConsecutionInit ==
    /\ l1Height \in 0..MaxHeight
    /\ rollupStatus \in [Rollups -> RollupStatuses]
    /\ lastFinCoveredH \in FuncsFromMap(Rollups,
            [r \in Rollups |-> IF l1Height = 0 THEN {0} ELSE 0..(l1Height - 1)])
    /\ maxCreditedH \in [Rollups -> 0..l1Height]
    /\ depExists \in [Deposits -> BOOLEAN]
    /\ depRollup \in FuncsFromMap(Deposits,
            [d \in Deposits |-> IF depExists[d] THEN Rollups ELSE {NoRollup}])
    /\ depUser \in FuncsFromMap(Deposits,
            [d \in Deposits |-> IF depExists[d] THEN Users ELSE {NoUser}])
    /\ depAmount = [d \in Deposits |-> IF depExists[d] THEN 1 ELSE 0]
    /\ depHeight \in FuncsFromMap(Deposits,
            [d \in Deposits |-> IF ~depExists[d] THEN {0} ELSE 1..l1Height])
    /\ depCredited \in FuncsFromMap(Deposits,
            [d \in Deposits |->
                IF ~depExists[d] THEN {FALSE}
                ELSE IF depHeight[d] <= lastFinCoveredH[depRollup[d]] THEN {TRUE}
                ELSE IF depHeight[d] > maxCreditedH[depRollup[d]] THEN {FALSE}
                ELSE BOOLEAN])
    /\ depEscaped \in FuncsFromMap(Deposits,
            [d \in Deposits |->
                IF depExists[d] /\ rollupStatus[depRollup[d]] = "ESCAPE_HATCH" /\ depHeight[d] > lastFinCoveredH[depRollup[d]]
                THEN BOOLEAN ELSE {FALSE}])
    /\ settleStatus \in [Settlements -> SettlementStatuses]
    /\ settleRollup \in FuncsFromMap(Settlements,
            [s \in Settlements |-> IF settleStatus[s] = "NONE" THEN {NoRollup} ELSE Rollups])
    /\ \A r \in Rollups : Cardinality({s \in Settlements : settleStatus[s] = "PENDING" /\ settleRollup[s] = r}) <= 1
    /\ pendingSettle = [r \in Rollups |->
            LET P == {s \in Settlements : settleStatus[s] = "PENDING" /\ settleRollup[s] = r}
            IN IF P = {} THEN NoSettlement ELSE CHOOSE s \in P : TRUE]
    /\ \A r \in Rollups : (pendingSettle[r] # NoSettlement) => rollupStatus[r] = "ACTIVE"
    /\ pendOverflowFraud \in FuncsFromMap(Rollups,
            [r \in Rollups |-> IF pendingSettle[r] = NoSettlement THEN {FALSE} ELSE BOOLEAN])
    /\ pendCoveredH \in FuncsFromMap(Rollups,
            [r \in Rollups |->
                IF pendingSettle[r] = NoSettlement THEN {0}
                ELSE IF pendOverflowFraud[r] THEN {lastFinCoveredH[r]}
                ELSE {h \in lastFinCoveredH[r]..l1Height :
                        (h = 0 \/ h < l1Height)
                        /\ \A d \in Deposits : (depExists[d] /\ depRollup[d] = r /\ depHeight[d] <= h) => depCredited[d]}])
    /\ wdStatus \in [Withdrawals -> WithdrawalStatuses]
    /\ wdRollup \in FuncsFromMap(Withdrawals,
            [w \in Withdrawals |-> IF wdStatus[w] = "NONE" THEN {NoRollup} ELSE Rollups])
    /\ wdUser \in FuncsFromMap(Withdrawals,
            [w \in Withdrawals |-> IF wdStatus[w] = "NONE" THEN {NoUser} ELSE Users])
    /\ wdSettle \in FuncsFromMap(Withdrawals,
            [w \in Withdrawals |->
                IF wdStatus[w] = "NONE" THEN {NoSettlement}
                ELSE {s \in Settlements :
                        (settleStatus[s] # "NONE" => settleRollup[s] = wdRollup[w])
                        /\ (wdStatus[w] = "CLAIMED" => settleStatus[s] = "FINALIZED")
                        /\ (wdStatus[w] = "REFUNDED" => settleStatus[s] = "SLASHED")}])
    /\ \A w1, w2 \in Withdrawals : (wdStatus[w1] # "NONE" /\ wdStatus[w2] # "NONE" /\ wdSettle[w1] = wdSettle[w2]) => wdRollup[w1] = wdRollup[w2]
    /\ wdAmount = [w \in Withdrawals |-> IF wdStatus[w] = "NONE" THEN 0 ELSE 1]
    /\ wdL1Claimed \in FuncsFromMap(Withdrawals,
            [w \in Withdrawals |->
                IF wdStatus[w] = "CLAIMED" THEN {TRUE}
                ELSE IF wdStatus[w] = "ESCROWED" /\ settleStatus[wdSettle[w]] = "FINALIZED" THEN BOOLEAN
                ELSE {FALSE}])
    /\ wdInflatedClaim \in FuncsFromMap(Withdrawals,
            [w \in Withdrawals |->
                IF wdStatus[w] = "ESCROWED"
                   /\ settleStatus[wdSettle[w]] = "PENDING"
                   /\ pendingSettle[wdRollup[w]] = wdSettle[w]
                   /\ pendOverflowFraud[wdRollup[w]]
                THEN BOOLEAN ELSE {FALSE}])
    /\ l2Reserved = [r \in Rollups |-> SumEscrowedL2Withdrawals(r)]
    /\ l2Withdrawn = [r \in Rollups |-> SumClaimedL2Withdrawals(r)]
    /\ l2Minted = [r \in Rollups |-> SumCreditedDeposits(r)]
    /\ \A r \in Rollups : l2Reserved[r] + l2Withdrawn[r] <= l2Minted[r]
    /\ \A r \in Rollups : l2Minted[r] - l2Withdrawn[r] <= MaxSupply
    /\ l2Avail \in FuncsFromMap(Rollups,
            [r \in Rollups |->
                LET target == l2Minted[r] - l2Reserved[r] - l2Withdrawn[r]
                IN {f \in [Users -> 0..target] : SumOver(Users, f) = target}])
    /\ finStateSnap \in FuncsFromMap(Rollups,
            [r \in Rollups |-> {f \in [Users -> 0..MaxSupply] : SumOver(Users, f) <= MaxSupply}])
    /\ escapedState \in FuncsFromMap(Rollups,
            [r \in Rollups |->
                IF rollupStatus[r] = "ACTIVE"
                THEN {[u \in Users |-> FALSE]}
                ELSE [Users -> BOOLEAN]])
    /\ pendStateSnap \in FuncsFromMap(Rollups,
            [r \in Rollups |->
                IF pendingSettle[r] = NoSettlement \/ pendOverflowFraud[r]
                THEN {[u \in Users |-> 0]}
                ELSE {f \in [Users -> 0..MaxSupply] : SumOver(Users, f) <= MaxSupply}])
    /\ rollupLocked \in FuncsFromMap(Rollups,
            [r \in Rollups |->
                IF rollupStatus[r] = "ACTIVE"
                THEN {SumL2Avail(r) + SumUnclaimedWithdrawalsAll(r) + SumUncreditedDeposits(r)}
                ELSE FinalizedEscapeLiability(r)..SumTotalDeposits(r)])
    /\ vaultBalance = SumOver(Rollups, rollupLocked)
    /\ IndInv

\* Negative-control ablation: starts in a valid SafetyInvariant state (State 1 satisfies
\* SafetyInvariant!) that omits PendingEscapeSolvency and violates SafetyInvariant in State 2.
SafetyOnlyAblationInit ==
    LET r0 == CHOOSE r \in Rollups : TRUE
        u0 == CHOOSE u \in Users : TRUE
        s0 == CHOOSE s \in Settlements : TRUE
    IN
    /\ l1Height = 2
    /\ rollupStatus = [r \in Rollups |-> "ACTIVE"]
    /\ lastFinCoveredH = [r \in Rollups |-> 0]
    /\ maxCreditedH = [r \in Rollups |-> 1]
    /\ depExists = [d \in Deposits |-> TRUE]
    /\ depRollup = [d \in Deposits |-> r0]
    /\ depUser = [d \in Deposits |-> u0]
    /\ depAmount = [d \in Deposits |-> 1]
    /\ depHeight = [d \in Deposits |-> 1]
    /\ depCredited = [d \in Deposits |-> TRUE]
    /\ depEscaped = [d \in Deposits |-> FALSE]
    /\ settleStatus = [s \in Settlements |-> IF s = s0 THEN "PENDING" ELSE "NONE"]
    /\ settleRollup = [s \in Settlements |-> IF s = s0 THEN r0 ELSE NoRollup]
    /\ pendingSettle = [r \in Rollups |-> IF r = r0 THEN s0 ELSE NoSettlement]
    /\ pendCoveredH = [r \in Rollups |-> IF r = r0 THEN 1 ELSE 0]
    /\ pendOverflowFraud = [r \in Rollups |-> FALSE]
    /\ wdStatus = [w \in Withdrawals |-> "NONE"]
    /\ wdRollup = [w \in Withdrawals |-> NoRollup]
    /\ wdUser = [w \in Withdrawals |-> NoUser]
    /\ wdSettle = [w \in Withdrawals |-> NoSettlement]
    /\ wdAmount = [w \in Withdrawals |-> 0]
    /\ wdL1Claimed = [w \in Withdrawals |-> FALSE]
    /\ wdInflatedClaim = [w \in Withdrawals |-> FALSE]
    /\ l2Reserved = [r \in Rollups |-> 0]
    /\ l2Withdrawn = [r \in Rollups |-> 0]
    /\ l2Minted = [r \in Rollups |-> IF r = r0 THEN Cardinality(Deposits) ELSE 0]
    /\ l2Avail = [r \in Rollups |-> [u \in Users |-> IF r = r0 /\ u = u0 THEN Cardinality(Deposits) ELSE 0]]
    /\ finStateSnap = [r \in Rollups |-> [u \in Users |-> 0]]
    /\ escapedState = [r \in Rollups |-> [u \in Users |-> FALSE]]
    /\ pendStateSnap = [r \in Rollups |-> [u \in Users |-> IF r = r0 /\ u = u0 THEN MaxSupply + 1 ELSE 0]]
    /\ rollupLocked = [r \in Rollups |-> IF r = r0 THEN Cardinality(Deposits) ELSE 0]
    /\ vaultBalance = Cardinality(Deposits)
    /\ SafetyInvariant

=============================================================================
