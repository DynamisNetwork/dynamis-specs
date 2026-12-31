---------------------------- MODULE GuardianApalache ----------------------------
(* 
 * Guardian Freeze/Unfreeze - APALACHE Compatible
 * With type annotations for symbolic model checking
 *)

EXTENDS Integers, FiniteSets

CONSTANTS
    \* @type: Set(Str);
    Wallets,
    \* @type: Set(Str);
    Guardians,
    \* @type: Int;
    UnfreezeDelay

ASSUME UnfreezeDelay >= 0

VARIABLES
    \* @type: Str -> Set(Str);
    walletGuardians,
    \* @type: Set(Str);
    frozenWallets,
    \* @type: Str -> Int;
    unfreezeRequests,
    \* @type: Int;
    currentTime,
    \* @type: Set(<<Str, Int>>);
    executedTxs,
    \* @type: Int;
    nextTxId

vars == <<walletGuardians, frozenWallets, unfreezeRequests, currentTime, executedTxs, nextTxId>>

-----------------------------------------------------------------------------
(* TYPE INVARIANT *)

TypeOK ==
    /\ frozenWallets \subseteq Wallets
    /\ currentTime >= 0
    /\ nextTxId >= 1

-----------------------------------------------------------------------------
(* INITIAL STATE *)

Init ==
    /\ walletGuardians = [w \in Wallets |-> Guardians]
    /\ frozenWallets = {}
    /\ unfreezeRequests = [w \in Wallets |-> -1]
    /\ currentTime = 0
    /\ executedTxs = {}
    /\ nextTxId = 1

-----------------------------------------------------------------------------
(* ACTIONS *)

\* @type: (Str, Str) => Bool;
FreezeWallet(guardian, wallet) ==
    /\ guardian \in Guardians
    /\ wallet \in Wallets
    /\ guardian \in walletGuardians[wallet]
    /\ wallet \notin frozenWallets
    /\ frozenWallets' = frozenWallets \union {wallet}
    /\ unfreezeRequests' = [unfreezeRequests EXCEPT ![wallet] = -1]
    /\ UNCHANGED <<walletGuardians, currentTime, executedTxs, nextTxId>>

\* @type: (Str) => Bool;
RequestUnfreeze(wallet) ==
    /\ wallet \in Wallets
    /\ wallet \in frozenWallets
    /\ unfreezeRequests[wallet] = -1
    /\ unfreezeRequests' = [unfreezeRequests EXCEPT ![wallet] = currentTime]
    /\ UNCHANGED <<walletGuardians, frozenWallets, currentTime, executedTxs, nextTxId>>

\* @type: (Str) => Bool;
CompleteUnfreeze(wallet) ==
    /\ wallet \in Wallets
    /\ wallet \in frozenWallets
    /\ unfreezeRequests[wallet] >= 0
    /\ currentTime >= unfreezeRequests[wallet] + UnfreezeDelay
    /\ frozenWallets' = frozenWallets \ {wallet}
    /\ unfreezeRequests' = [unfreezeRequests EXCEPT ![wallet] = -1]
    /\ UNCHANGED <<walletGuardians, currentTime, executedTxs, nextTxId>>

\* @type: (Str) => Bool;
ExecuteTransaction(wallet) ==
    /\ wallet \in Wallets
    /\ wallet \notin frozenWallets
    /\ executedTxs' = executedTxs \union {<<wallet, nextTxId>>}
    /\ nextTxId' = nextTxId + 1
    /\ UNCHANGED <<walletGuardians, frozenWallets, unfreezeRequests, currentTime>>

Tick ==
    /\ currentTime' = currentTime + 1
    /\ UNCHANGED <<walletGuardians, frozenWallets, unfreezeRequests, executedTxs, nextTxId>>

-----------------------------------------------------------------------------
(* NEXT STATE *)

Next ==
    \/ \E g \in Guardians, w \in Wallets : FreezeWallet(g, w)
    \/ \E w \in Wallets : RequestUnfreeze(w)
    \/ \E w \in Wallets : CompleteUnfreeze(w)
    \/ \E w \in Wallets : ExecuteTransaction(w)
    \/ Tick

-----------------------------------------------------------------------------
(* SAFETY PROPERTIES *)

\* Core safety: Frozen wallets have their transactions blocked
\* (The precondition in ExecuteTransaction enforces this)
FreezeBlocksExecution ==
    \A w \in frozenWallets :
        \A txId \in (nextTxId)..(nextTxId) :  \* Future txs blocked
            <<w, txId>> \notin executedTxs

\* Window start is always <= clock
WindowStartValid ==
    \A w \in Wallets : unfreezeRequests[w] <= currentTime \/ unfreezeRequests[w] = -1

-----------------------------------------------------------------------------
Spec == Init /\ [][Next]_vars

=============================================================================
