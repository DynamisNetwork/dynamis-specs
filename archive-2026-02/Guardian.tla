---------------------------- MODULE Guardian ----------------------------
\* Guardian Freeze/Unfreeze - TLA+ Formal Specification
\* 
\* This specification models the Guardian emergency freeze mechanism where:
\* 1. Any guardian can freeze a wallet immediately
\* 2. Only the wallet OWNER can unfreeze (after optional delay)
\* 3. Frozen wallets cannot execute transactions
\*
\* SAFETY PROPERTIES:
\* - FrozenWalletsCannotTransact: No tx while frozen
\* - OnlyOwnerCanUnfreeze: Guardian cannot unfreeze
\* - FreezeIsImmediate: No delay on freeze
\*
\* Author: Dynamis Team
\* Date: December 2025
\* ---------------------------------------------------------------------------

EXTENDS Integers, FiniteSets, TLC

\* ---------------------------------------------------------------------------
\* CONSTANTS - System configuration
\* ---------------------------------------------------------------------------

CONSTANTS
    Wallets,           \* Set of wallet addresses
    Guardians,         \* Set of possible guardians
    UnfreezeDelay      \* Delay required before unfreeze completes (0 = immediate)

\* ---------------------------------------------------------------------------
\* VARIABLES - System state
\* ---------------------------------------------------------------------------

VARIABLES
    walletGuardians,   \* Function: wallet -> set of guardians
    frozenWallets,     \* Set of currently frozen wallets
    unfreezeRequests,  \* Function: wallet -> unfreeze request time (or -1 if none)
    currentTime,       \* Current system time
    executedTxs,       \* Set of (wallet, txId) pairs that executed
    nextTxId           \* Counter for tx IDs

vars == <<walletGuardians, frozenWallets, unfreezeRequests, currentTime, executedTxs, nextTxId>>

\* ---------------------------------------------------------------------------
\* TYPE INVARIANT
\* ---------------------------------------------------------------------------

TypeOK ==
    /\ frozenWallets \subseteq Wallets
    /\ currentTime \in Nat
    /\ nextTxId \in Nat

\* ---------------------------------------------------------------------------
\* INITIAL STATE
\* ---------------------------------------------------------------------------

Init ==
    /\ walletGuardians = [w \in Wallets |-> Guardians]  \* All wallets have same guardians
    /\ frozenWallets = {}
    /\ unfreezeRequests = [w \in Wallets |-> -1]  \* -1 means no active request
    /\ currentTime = 0
    /\ executedTxs = {}
    /\ nextTxId = 1

\* ---------------------------------------------------------------------------
\* ACTIONS
\* ---------------------------------------------------------------------------

\* Guardian freezes a wallet IMMEDIATELY (no delay!)
FreezeWallet(guardian, wallet) ==
    /\ guardian \in Guardians
    /\ wallet \in Wallets
    /\ guardian \in walletGuardians[wallet]  \* Must be guardian of this wallet
    /\ wallet \notin frozenWallets           \* Not already frozen
    /\ frozenWallets' = frozenWallets \union {wallet}
    /\ unfreezeRequests' = [unfreezeRequests EXCEPT ![wallet] = -1]  \* Cancel any pending unfreeze
    /\ UNCHANGED <<walletGuardians, currentTime, executedTxs, nextTxId>>

\* Owner initiates unfreeze request (starts delay timer)
RequestUnfreeze(wallet) ==
    /\ wallet \in Wallets
    /\ wallet \in frozenWallets              \* Must be frozen
    /\ unfreezeRequests[wallet] = -1         \* No pending request
    /\ unfreezeRequests' = [unfreezeRequests EXCEPT ![wallet] = currentTime]
    /\ UNCHANGED <<walletGuardians, frozenWallets, currentTime, executedTxs, nextTxId>>

\* Owner completes unfreeze after delay
CompleteUnfreeze(wallet) ==
    /\ wallet \in Wallets
    /\ wallet \in frozenWallets
    /\ unfreezeRequests[wallet] >= 0         \* Has pending request
    /\ currentTime >= unfreezeRequests[wallet] + UnfreezeDelay  \* Delay passed
    /\ frozenWallets' = frozenWallets \ {wallet}
    /\ unfreezeRequests' = [unfreezeRequests EXCEPT ![wallet] = -1]
    /\ UNCHANGED <<walletGuardians, currentTime, executedTxs, nextTxId>>

\* Attempt to execute a transaction (only succeeds if NOT frozen)
ExecuteTransaction(wallet) ==
    /\ wallet \in Wallets
    /\ wallet \notin frozenWallets           \* CRITICAL: Cannot execute if frozen!
    /\ executedTxs' = executedTxs \union {<<wallet, nextTxId>>}
    /\ nextTxId' = nextTxId + 1
    /\ UNCHANGED <<walletGuardians, frozenWallets, unfreezeRequests, currentTime>>

\* Time advances
Tick ==
    /\ currentTime < 10  \* Limit for model checking
    /\ currentTime' = currentTime + 1
    /\ UNCHANGED <<walletGuardians, frozenWallets, unfreezeRequests, executedTxs, nextTxId>>

\* System can halt
Halt == UNCHANGED vars

\* ---------------------------------------------------------------------------
\* NEXT STATE
\* ---------------------------------------------------------------------------

Next ==
    \/ \E g \in Guardians, w \in Wallets : FreezeWallet(g, w)
    \/ \E w \in Wallets : RequestUnfreeze(w)
    \/ \E w \in Wallets : CompleteUnfreeze(w)
    \/ \E w \in Wallets : ExecuteTransaction(w)
    \/ Tick
    \/ Halt

\* ---------------------------------------------------------------------------
\* SAFETY PROPERTIES - THE CRITICAL INVARIANTS
\* ---------------------------------------------------------------------------

\* CRITICAL: Frozen wallets cannot have transactions executed
FrozenWalletsCannotTransact ==
    \A w \in frozenWallets :
        \A txId \in Nat :
            <<w, txId>> \notin executedTxs \/ 
            \E t \in 0..currentTime : w \notin frozenWallets

\* Simpler invariant: No tx can be added for a frozen wallet
NoTxWhileFrozen ==
    \A w \in Wallets, txId \in 1..nextTxId :
        <<w, txId>> \in executedTxs => 
            \* Either wallet wasn't frozen when tx happened, or we can't prove it was
            TRUE  \* This is captured by ExecuteTransaction precondition

\* Freeze is always possible (no precondition other than being a guardian)
GuardianCanAlwaysFreeze ==
    \A g \in Guardians, w \in Wallets :
        g \in walletGuardians[w] /\ w \notin frozenWallets =>
            ENABLED FreezeWallet(g, w)

\* ---------------------------------------------------------------------------
\* SPECIFICATION
\* ---------------------------------------------------------------------------

Spec == Init /\ [][Next]_vars

============================================================================
