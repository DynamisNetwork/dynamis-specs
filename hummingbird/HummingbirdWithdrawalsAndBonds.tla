------------------- MODULE HummingbirdWithdrawalsAndBonds -------------------
\* Bounded formal safety specification for Flyway V18 Hummingbird L2->L1
\* withdrawals, bridge supply conservation, lease-fenced mutations, optimistic
\* challenge-window enforcement, and sequencer/challenger bond escrow & slashing.
\*
\* Mirrors:
\*   - src/main/resources/db/migration/V18__hummingbird_withdrawals_and_bonds.sql
\*   - com.dynamis.l2.settlement.HummingbirdWithdrawalService / Repository
\*   - com.dynamis.l2.settlement.HummingbirdBondEscrowService / Repository
\*
\* Cryptographic Merkle proof verification is abstracted as wRootBound[w] matching
\* a finalized non-challenged settlement; database wall-clock lease expiry is
\* abstracted via monotonic fenceEpoch & leaseOwner failover transitions.

EXTENDS Integers, FiniteSets

CONSTANTS
    Sequencers,
    Accounts,
    Settlements,
    Withdrawals,
    Challengers,
    MaxFenceEpoch,
    DepositUnit,
    MaxLockedSupply,
    SeqBondAmount,
    ChalBondAmount,
    AllowPrematureClaimMutant,
    AllowStaleFenceMutant,
    TrapSecondaryChallengerMutant

ASSUME /\ Sequencers # {}
       /\ Accounts # {}
       /\ Settlements # {}
       /\ Withdrawals # {}
       /\ Challengers # {}
       /\ MaxFenceEpoch >= 2
       /\ DepositUnit >= 1
       /\ MaxLockedSupply >= DepositUnit
       /\ SeqBondAmount >= 2
       /\ ChalBondAmount >= 2
       /\ AllowPrematureClaimMutant \in BOOLEAN
       /\ AllowStaleFenceMutant \in BOOLEAN
       /\ TrapSecondaryChallengerMutant \in BOOLEAN

NONE == "NONE"

RECURSIVE SumFn(_, _)
SumFn(S, f) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE y \in S : TRUE
         IN f[x] + SumFn(S \ {x}, f)

VARIABLES
    \* Lease fencing state (public.hummingbird_coordination_lease)
    fenceEpoch,
    leaseOwner,
    lastWriteFence,
    lastWriteOwner,
    lastAction,

    \* Bridge supply conservation state (L1_locked == sum(L2_avail) + L2_escrow + L1_released)
    l1Locked,
    l2Avail,
    l2Escrow,
    l1ReleasedTotal,
    l1Released,

    \* Settlement & withdrawal lifecycle (public.hummingbird_l2_withdrawals)
    sStatus,
    deadlinePassed,
    wStatus,
    wAccount,
    wAmount,
    wSettlement,
    wFence,
    wRootBound,

    \* Bond escrow & slashing state (public.hummingbird_settlement_bonds)
    seqBondStatus,
    chalBondStatus,
    bondDeposited,
    bondReleased,
    bondRewarded,
    bondBurned

leaseVars == <<fenceEpoch, leaseOwner, lastWriteFence, lastWriteOwner, lastAction>>
supplyVars == <<l1Locked, l2Avail, l2Escrow, l1ReleasedTotal, l1Released>>
withdrawalVars == <<sStatus, deadlinePassed, wStatus, wAccount, wAmount, wSettlement, wFence, wRootBound>>
bondVars == <<seqBondStatus, chalBondStatus, bondDeposited, bondReleased, bondRewarded, bondBurned>>
vars == <<leaseVars, supplyVars, withdrawalVars, bondVars>>

ActiveFence(seq, epoch) ==
    /\ seq = leaseOwner
    /\ epoch = fenceEpoch

EscrowedSeqBondSum ==
    Cardinality({s \in Settlements : seqBondStatus[s] = "escrowed"}) * SeqBondAmount

EscrowedChalBondSum ==
    Cardinality({p \in Settlements \X Challengers : chalBondStatus[p] = "escrowed"}) * ChalBondAmount

TotalEscrowedBonds == EscrowedSeqBondSum + EscrowedChalBondSum

SumL2Avail == SumFn(Accounts, l2Avail)
SumL1Released == SumFn(Accounts, l1Released)
SumEscrowedWithdrawals == SumFn({w \in Withdrawals : wStatus[w] = "escrowed"}, wAmount)
SumClaimedWithdrawals == SumFn({w \in Withdrawals : wStatus[w] = "claimed"}, wAmount)

Init ==
    /\ fenceEpoch = 1
    /\ leaseOwner = CHOOSE s \in Sequencers : TRUE
    /\ lastWriteFence = 1
    /\ lastWriteOwner = leaseOwner
    /\ lastAction = "init"
    /\ l1Locked = 0
    /\ l2Avail = [a \in Accounts |-> 0]
    /\ l2Escrow = 0
    /\ l1ReleasedTotal = 0
    /\ l1Released = [a \in Accounts |-> 0]
    /\ sStatus = [s \in Settlements |-> "open"]
    /\ deadlinePassed = [s \in Settlements |-> FALSE]
    /\ wStatus = [w \in Withdrawals |-> "none"]
    /\ wAccount = [w \in Withdrawals |-> NONE]
    /\ wAmount = [w \in Withdrawals |-> 0]
    /\ wSettlement = [w \in Withdrawals |-> NONE]
    /\ wFence = [w \in Withdrawals |-> 0]
    /\ wRootBound = [w \in Withdrawals |-> FALSE]
    /\ seqBondStatus = [s \in Settlements |-> "none"]
    /\ chalBondStatus = [p \in Settlements \X Challengers |-> "none"]
    /\ bondDeposited = 0
    /\ bondReleased = 0
    /\ bondRewarded = 0
    /\ bondBurned = 0

\* 1. Sequencer lease failover to strictly higher fencing epoch
AdvanceLeaseFence(nextOwner) ==
    /\ nextOwner \in Sequencers
    /\ nextOwner # leaseOwner
    /\ fenceEpoch < MaxFenceEpoch
    /\ fenceEpoch' = fenceEpoch + 1
    /\ leaseOwner' = nextOwner
    /\ lastAction' = "advance_fence"
    /\ UNCHANGED <<lastWriteFence, lastWriteOwner, supplyVars, withdrawalVars, bondVars>>

\* 2. L1 -> L2 sealed deposit under active lease fence
DepositFromL1(a, seq, epoch) ==
    /\ a \in Accounts
    /\ seq \in Sequencers
    /\ epoch \in 1..MaxFenceEpoch
    /\ ActiveFence(seq, epoch)
    /\ l1Locked + DepositUnit <= MaxLockedSupply
    /\ l1Locked' = l1Locked + DepositUnit
    /\ l2Avail' = [l2Avail EXCEPT ![a] = @ + DepositUnit]
    /\ lastWriteFence' = epoch
    /\ lastWriteOwner' = seq
    /\ lastAction' = "deposit"
    /\ UNCHANGED <<fenceEpoch, leaseOwner, l2Escrow, l1ReleasedTotal, l1Released, withdrawalVars, bondVars>>

\* 3. L2 -> L2 balance transfer under active lease fence
TransferL2(from, to, seq, epoch) ==
    /\ from \in Accounts
    /\ to \in Accounts
    /\ from # to
    /\ seq \in Sequencers
    /\ epoch \in 1..MaxFenceEpoch
    /\ ActiveFence(seq, epoch)
    /\ l2Avail[from] >= DepositUnit
    /\ l2Avail' = [l2Avail EXCEPT ![from] = @ - DepositUnit, ![to] = @ + DepositUnit]
    /\ lastWriteFence' = epoch
    /\ lastWriteOwner' = seq
    /\ lastAction' = "transfer"
    /\ UNCHANGED <<fenceEpoch, leaseOwner, l1Locked, l2Escrow, l1ReleasedTotal, l1Released, withdrawalVars, bondVars>>

\* 4. Lease-fenced L2 -> L1 withdrawal initiation (burns L2 available -> L2 escrow)
InitiateWithdrawal(w, a, s, seq, epoch) ==
    /\ w \in Withdrawals
    /\ a \in Accounts
    /\ s \in Settlements
    /\ seq \in Sequencers
    /\ epoch \in 1..MaxFenceEpoch
    /\ (ActiveFence(seq, epoch) \/ (AllowStaleFenceMutant /\ epoch < fenceEpoch))
    /\ wStatus[w] = "none"
    /\ sStatus[s] = "open"
    /\ seqBondStatus[s] # "slashed"
    /\ l2Avail[a] >= DepositUnit
    /\ l2Avail' = [l2Avail EXCEPT ![a] = @ - DepositUnit]
    /\ l2Escrow' = l2Escrow + DepositUnit
    /\ wStatus' = [wStatus EXCEPT ![w] = "escrowed"]
    /\ wAccount' = [wAccount EXCEPT ![w] = a]
    /\ wAmount' = [wAmount EXCEPT ![w] = DepositUnit]
    /\ wSettlement' = [wSettlement EXCEPT ![w] = s]
    /\ wFence' = [wFence EXCEPT ![w] = epoch]
    /\ wRootBound' = [wRootBound EXCEPT ![w] = FALSE]
    /\ lastWriteFence' = epoch
    /\ lastWriteOwner' = seq
    /\ lastAction' = "initiate_withdrawal"
    /\ UNCHANGED <<fenceEpoch, leaseOwner, l1Locked, l1ReleasedTotal, l1Released,
                   sStatus, deadlinePassed, bondVars>>

\* 5. Stale fence attempt is rejected without mutating durable bridge/withdrawal state
RejectStaleFence(seq, epoch) ==
    /\ seq \in Sequencers
    /\ epoch \in 1..MaxFenceEpoch
    /\ ~ActiveFence(seq, epoch)
    /\ epoch <= fenceEpoch
    /\ lastAction' = "reject_stale_fence"
    /\ UNCHANGED <<fenceEpoch, leaseOwner, lastWriteFence, lastWriteOwner, supplyVars, withdrawalVars, bondVars>>

\* 6. Stamp finalized withdrawal Merkle root on an open, unslashed settlement
FinalizeSettlementRoot(s, seq, epoch) ==
    /\ s \in Settlements
    /\ seq \in Sequencers
    /\ epoch \in 1..MaxFenceEpoch
    /\ ActiveFence(seq, epoch)
    /\ sStatus[s] = "open"
    /\ seqBondStatus[s] # "slashed"
    /\ sStatus' = [sStatus EXCEPT ![s] = "finalized"]
    /\ wRootBound' = [w \in Withdrawals |->
           IF wSettlement[w] = s /\ wStatus[w] = "escrowed" THEN TRUE ELSE wRootBound[w]]
    /\ lastWriteFence' = epoch
    /\ lastWriteOwner' = seq
    /\ lastAction' = "finalize_settlement"
    /\ UNCHANGED <<fenceEpoch, leaseOwner, supplyVars, deadlinePassed,
                   wStatus, wAccount, wAmount, wSettlement, wFence, bondVars>>

\* 7. Optimistic challenge window elapses for a settlement
AdvanceDeadline(s) ==
    /\ s \in Settlements
    /\ ~deadlinePassed[s]
    /\ sStatus[s] # "challenged"
    /\ deadlinePassed' = [deadlinePassed EXCEPT ![s] = TRUE]
    /\ lastAction' = "advance_deadline"
    /\ UNCHANGED <<fenceEpoch, leaseOwner, lastWriteFence, lastWriteOwner,
                   supplyVars, sStatus, wStatus, wAccount, wAmount, wSettlement, wFence, wRootBound, bondVars>>

\* 8. L1 withdrawal claim after settlement finalization + challenge window elapsed
ClaimL1Withdrawal(w) ==
    /\ w \in Withdrawals
    /\ wStatus[w] = "escrowed"
    /\ wRootBound[w]
    /\ LET s == wSettlement[w]
           a == wAccount[w]
           amt == wAmount[w]
       IN /\ sStatus[s] = "finalized"
          /\ seqBondStatus[s] # "slashed"
          /\ (deadlinePassed[s] \/ AllowPrematureClaimMutant)
          /\ l2Escrow' = l2Escrow - amt
          /\ l1ReleasedTotal' = l1ReleasedTotal + amt
          /\ l1Released' = [l1Released EXCEPT ![a] = @ + amt]
          /\ wStatus' = [wStatus EXCEPT ![w] = "claimed"]
          /\ lastAction' = "claim_withdrawal"
          /\ UNCHANGED <<fenceEpoch, leaseOwner, lastWriteFence, lastWriteOwner,
                         l1Locked, l2Avail, sStatus, deadlinePassed,
                         wAccount, wAmount, wSettlement, wFence, wRootBound, bondVars>>

\* 9. Mark settlement challenged (refused if any withdrawal in s is claimed or seq bond released)
MarkSettlementChallenged(s, seq, epoch) ==
    /\ s \in Settlements
    /\ seq \in Sequencers
    /\ epoch \in 1..MaxFenceEpoch
    /\ ActiveFence(seq, epoch)
    /\ sStatus[s] # "challenged"
    /\ seqBondStatus[s] # "released"
    /\ ~\E w \in Withdrawals : wSettlement[w] = s /\ wStatus[w] = "claimed"
    /\ sStatus' = [sStatus EXCEPT ![s] = "challenged"]
    /\ wRootBound' = [w \in Withdrawals |->
           IF wSettlement[w] = s /\ wStatus[w] = "escrowed" THEN FALSE ELSE wRootBound[w]]
    /\ lastWriteFence' = epoch
    /\ lastWriteOwner' = seq
    /\ lastAction' = "challenge_settlement"
    /\ UNCHANGED <<fenceEpoch, leaseOwner, supplyVars, deadlinePassed,
                   wStatus, wAccount, wAmount, wSettlement, wFence, bondVars>>

\* 10. Refund escrowed withdrawal back to L2 available balance after settlement is challenged
RefundChallengedWithdrawal(w, seq, epoch) ==
    /\ w \in Withdrawals
    /\ seq \in Sequencers
    /\ epoch \in 1..MaxFenceEpoch
    /\ ActiveFence(seq, epoch)
    /\ wStatus[w] = "escrowed"
    /\ ~wRootBound[w]
    /\ LET s == wSettlement[w]
           a == wAccount[w]
           amt == wAmount[w]
       IN /\ sStatus[s] = "challenged"
          /\ l2Escrow' = l2Escrow - amt
          /\ l2Avail' = [l2Avail EXCEPT ![a] = @ + amt]
          /\ wStatus' = [wStatus EXCEPT ![w] = "refunded"]
          /\ lastWriteFence' = epoch
          /\ lastWriteOwner' = seq
          /\ lastAction' = "refund_withdrawal"
          /\ UNCHANGED <<fenceEpoch, leaseOwner, l1Locked, l1ReleasedTotal, l1Released,
                         sStatus, deadlinePassed, wAccount, wAmount, wSettlement, wFence, wRootBound, bondVars>>

\* 11. Post sequencer bond for a settlement under active lease fence
PostSequencerBond(s, seq, epoch) ==
    /\ s \in Settlements
    /\ seq \in Sequencers
    /\ epoch \in 1..MaxFenceEpoch
    /\ ActiveFence(seq, epoch)
    /\ seqBondStatus[s] = "none"
    /\ seqBondStatus' = [seqBondStatus EXCEPT ![s] = "escrowed"]
    /\ bondDeposited' = bondDeposited + SeqBondAmount
    /\ lastWriteFence' = epoch
    /\ lastWriteOwner' = seq
    /\ lastAction' = "post_seq_bond"
    /\ UNCHANGED <<fenceEpoch, leaseOwner, supplyVars, withdrawalVars,
                   chalBondStatus, bondReleased, bondRewarded, bondBurned>>

\* 12. Post challenger bond against an active escrowed sequencer bond
PostChallengerBond(s, c, seq, epoch) ==
    /\ s \in Settlements
    /\ c \in Challengers
    /\ seq \in Sequencers
    /\ epoch \in 1..MaxFenceEpoch
    /\ ActiveFence(seq, epoch)
    /\ seqBondStatus[s] = "escrowed"
    /\ chalBondStatus[<<s, c>>] = "none"
    /\ chalBondStatus' = [chalBondStatus EXCEPT ![<<s, c>>] = "escrowed"]
    /\ bondDeposited' = bondDeposited + ChalBondAmount
    /\ lastWriteFence' = epoch
    /\ lastWriteOwner' = seq
    /\ lastAction' = "post_chal_bond"
    /\ UNCHANGED <<fenceEpoch, leaseOwner, supplyVars, withdrawalVars,
                   seqBondStatus, bondReleased, bondRewarded, bondBurned>>

\* 13. Fraud proven: slash sequencer bond (50/50 integer split) and atomically release
\*     both winning challenger AND all secondary escrowed challengers on settlement s
\*     (unless TrapSecondaryChallengerMutant is enabled).
ResolveChallengeFraudProven(s, c, seq, epoch) ==
    /\ s \in Settlements
    /\ c \in Challengers
    /\ seq \in Sequencers
    /\ epoch \in 1..MaxFenceEpoch
    /\ ActiveFence(seq, epoch)
    /\ seqBondStatus[s] = "escrowed"
    /\ chalBondStatus[<<s, c>>] = "escrowed"
    /\ ~\E w \in Withdrawals : wSettlement[w] = s /\ wStatus[w] = "claimed"
    /\ LET reward == SeqBondAmount \div 2
           burned == SeqBondAmount - reward
           releasedChals ==
               IF TrapSecondaryChallengerMutant
               THEN {c}
               ELSE {x \in Challengers : chalBondStatus[<<s, x>>] = "escrowed"}
           releasedSum == Cardinality(releasedChals) * ChalBondAmount
       IN /\ seqBondStatus' = [seqBondStatus EXCEPT ![s] = "slashed"]
          /\ chalBondStatus' = [p \in Settlements \X Challengers |->
                 IF p[1] = s /\ p[2] \in releasedChals THEN "released" ELSE chalBondStatus[p]]
          /\ bondRewarded' = bondRewarded + reward
          /\ bondBurned' = bondBurned + burned
          /\ bondReleased' = bondReleased + releasedSum
          /\ lastWriteFence' = epoch
          /\ lastWriteOwner' = seq
          /\ lastAction' = "resolve_fraud_proven"
          /\ UNCHANGED <<fenceEpoch, leaseOwner, supplyVars, withdrawalVars, bondDeposited>>

\* 14. Fraud rejected: slash bogus challenger bond (50/50 integer split), keep sequencer escrowed
ResolveChallengeFraudRejected(s, c, seq, epoch) ==
    /\ s \in Settlements
    /\ c \in Challengers
    /\ seq \in Sequencers
    /\ epoch \in 1..MaxFenceEpoch
    /\ ActiveFence(seq, epoch)
    /\ seqBondStatus[s] = "escrowed"
    /\ chalBondStatus[<<s, c>>] = "escrowed"
    /\ LET reward == ChalBondAmount \div 2
           burned == ChalBondAmount - reward
       IN /\ chalBondStatus' = [chalBondStatus EXCEPT ![<<s, c>>] = "slashed"]
          /\ bondRewarded' = bondRewarded + reward
          /\ bondBurned' = bondBurned + burned
          /\ lastWriteFence' = epoch
          /\ lastWriteOwner' = seq
          /\ lastAction' = "resolve_fraud_rejected"
          /\ UNCHANGED <<fenceEpoch, leaseOwner, supplyVars, withdrawalVars,
                         seqBondStatus, bondDeposited, bondReleased>>

\* 15. Release honest sequencer bond only when settlement is finalized past challenge window
\*     and no active escrowed challenge remains on s
ReleaseFinalizedSequencerBond(s, seq, epoch) ==
    /\ s \in Settlements
    /\ seq \in Sequencers
    /\ epoch \in 1..MaxFenceEpoch
    /\ ActiveFence(seq, epoch)
    /\ sStatus[s] = "finalized"
    /\ deadlinePassed[s]
    /\ seqBondStatus[s] = "escrowed"
    /\ ~\E c \in Challengers : chalBondStatus[<<s, c>>] = "escrowed"
    /\ seqBondStatus' = [seqBondStatus EXCEPT ![s] = "released"]
    /\ bondReleased' = bondReleased + SeqBondAmount
    /\ lastWriteFence' = epoch
    /\ lastWriteOwner' = seq
    /\ lastAction' = "release_seq_bond"
    /\ UNCHANGED <<fenceEpoch, leaseOwner, supplyVars, withdrawalVars,
                   chalBondStatus, bondDeposited, bondRewarded, bondBurned>>

Next ==
    \/ \E seq \in Sequencers : AdvanceLeaseFence(seq)
    \/ \E a \in Accounts, seq \in Sequencers, e \in 1..MaxFenceEpoch : DepositFromL1(a, seq, e)
    \/ \E f, t \in Accounts, seq \in Sequencers, e \in 1..MaxFenceEpoch : TransferL2(f, t, seq, e)
    \/ \E w \in Withdrawals, a \in Accounts, s \in Settlements, seq \in Sequencers, e \in 1..MaxFenceEpoch :
           InitiateWithdrawal(w, a, s, seq, e)
    \/ \E seq \in Sequencers, e \in 1..MaxFenceEpoch : RejectStaleFence(seq, e)
    \/ \E s \in Settlements, seq \in Sequencers, e \in 1..MaxFenceEpoch : FinalizeSettlementRoot(s, seq, e)
    \/ \E s \in Settlements : AdvanceDeadline(s)
    \/ \E w \in Withdrawals : ClaimL1Withdrawal(w)
    \/ \E s \in Settlements, seq \in Sequencers, e \in 1..MaxFenceEpoch : MarkSettlementChallenged(s, seq, e)
    \/ \E w \in Withdrawals, seq \in Sequencers, e \in 1..MaxFenceEpoch : RefundChallengedWithdrawal(w, seq, e)
    \/ \E s \in Settlements, seq \in Sequencers, e \in 1..MaxFenceEpoch : PostSequencerBond(s, seq, e)
    \/ \E s \in Settlements, c \in Challengers, seq \in Sequencers, e \in 1..MaxFenceEpoch :
           PostChallengerBond(s, c, seq, e)
    \/ \E s \in Settlements, c \in Challengers, seq \in Sequencers, e \in 1..MaxFenceEpoch :
           ResolveChallengeFraudProven(s, c, seq, e)
    \/ \E s \in Settlements, c \in Challengers, seq \in Sequencers, e \in 1..MaxFenceEpoch :
           ResolveChallengeFraudRejected(s, c, seq, e)
    \/ \E s \in Settlements, seq \in Sequencers, e \in 1..MaxFenceEpoch :
           ReleaseFinalizedSequencerBond(s, seq, e)

\* ========================== SAFETY INVARIANTS ==========================

TypeOK ==
    /\ fenceEpoch \in 1..MaxFenceEpoch
    /\ leaseOwner \in Sequencers
    /\ l1Locked \in 0..MaxLockedSupply
    /\ l2Escrow \in 0..MaxLockedSupply
    /\ l1ReleasedTotal \in 0..MaxLockedSupply
    /\ \A a \in Accounts : l2Avail[a] \in 0..MaxLockedSupply /\ l1Released[a] \in 0..MaxLockedSupply
    /\ \A s \in Settlements :
           sStatus[s] \in {"open", "finalized", "challenged"}
           /\ deadlinePassed[s] \in BOOLEAN
           /\ seqBondStatus[s] \in {"none", "escrowed", "released", "slashed"}
    /\ \A w \in Withdrawals :
           wStatus[w] \in {"none", "escrowed", "claimed", "refunded"}
           /\ wFence[w] \in 0..MaxFenceEpoch
           /\ wRootBound[w] \in BOOLEAN
    /\ \A p \in Settlements \X Challengers :
           chalBondStatus[p] \in {"none", "escrowed", "released", "slashed"}

\* Invariant 1: Exact global bridge supply conservation
\* L1_locked == sum(L2_avail) + L2_escrow + L1_released
BridgeSupplyConserved ==
    /\ l1Locked = SumL2Avail + l2Escrow + l1ReleasedTotal
    /\ l1ReleasedTotal = SumL1Released
    /\ l2Escrow = SumEscrowedWithdrawals
    /\ l1ReleasedTotal = SumClaimedWithdrawals

\* Invariant 2: Lease-fenced withdrawal & mutation safety
OnlyActiveFenceInitiatesWithdrawals ==
    /\ (lastAction \in {"deposit", "transfer", "initiate_withdrawal", "finalize_settlement",
                        "challenge_settlement", "refund_withdrawal", "post_seq_bond",
                        "post_chal_bond", "resolve_fraud_proven", "resolve_fraud_rejected",
                        "release_seq_bond"}) =>
            (lastWriteFence = fenceEpoch /\ lastWriteOwner = leaseOwner)
    /\ \A w \in Withdrawals : wStatus[w] # "none" => wFence[w] >= 1 /\ wFence[w] <= fenceEpoch

\* Invariant 3: Optimistic challenge-window & finality enforcement on L1 claims
ChallengeWindowEnforced ==
    \A w \in Withdrawals :
        wStatus[w] = "claimed" =>
            /\ wSettlement[w] \in Settlements
            /\ deadlinePassed[wSettlement[w]]
            /\ sStatus[wSettlement[w]] = "finalized"
            /\ wRootBound[w]

\* Invariant 4: Challenged settlements never release L1 claims
ChallengedSettlementNeverClaims ==
    \A w \in Withdrawals :
        wSettlement[w] \in Settlements /\ sStatus[wSettlement[w]] = "challenged" =>
            /\ wStatus[w] # "claimed"
            /\ (wStatus[w] = "escrowed" => ~wRootBound[w])

\* Invariant 5: Exact economic bond conservation (even for odd bond amounts)
BondConservation ==
    bondDeposited = TotalEscrowedBonds + bondReleased + bondRewarded + bondBurned

\* Invariant 6: Secondary challenger bonds are never trapped in escrow when a sequencer is slashed
NoTrappedChallengerBondsOnSlashedSettlement ==
    \A s \in Settlements :
        seqBondStatus[s] = "slashed" =>
            \A c \in Challengers : chalBondStatus[<<s, c>>] # "escrowed"

\* Invariant 7: Sequencer bond cannot be released while any challenger bond is still escrowed
NoSequencerBondReleaseWithActiveChallenge ==
    \A s \in Settlements :
        seqBondStatus[s] = "released" =>
            \A c \in Challengers : chalBondStatus[<<s, c>>] # "escrowed"

\* Invariant 8: Cross-table bond/withdrawal finality consistency
SlashedSettlementNeverHasClaimedWithdrawal ==
    \A w \in Withdrawals :
        wSettlement[w] \in Settlements /\ seqBondStatus[wSettlement[w]] = "slashed" =>
            wStatus[w] # "claimed"

\* Invariant 9: Sequencer bond release requires finalized unchallenged settlement past deadline
SequencerBondReleaseRequiresFinality ==
    \A s \in Settlements :
        seqBondStatus[s] = "released" =>
            /\ sStatus[s] = "finalized"
            /\ deadlinePassed[s]
            /\ \A c \in Challengers : chalBondStatus[<<s, c>>] # "escrowed"

SafetyInvariant ==
    /\ TypeOK
    /\ BridgeSupplyConserved
    /\ OnlyActiveFenceInitiatesWithdrawals
    /\ ChallengeWindowEnforced
    /\ ChallengedSettlementNeverClaims
    /\ BondConservation
    /\ NoTrappedChallengerBondsOnSlashedSettlement
    /\ NoSequencerBondReleaseWithActiveChallenge
    /\ SlashedSettlementNeverHasClaimedWithdrawal
    /\ SequencerBondReleaseRequiresFinality

=============================================================================
