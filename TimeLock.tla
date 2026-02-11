---------------------------- MODULE TimeLock ----------------------------
\* TimeLock Vault - TLA+ Formal Specification
\* 
\* This specification models the TimeLock delay mechanism where
\* a transaction can ONLY execute AFTER a minimum delay has passed.
\*
\* PROPERTY TO PROVE: It is impossible to execute a time-locked 
\* transaction before its unlock time.
\*
\* Author: Dynamis Team
\* Date: December 2025
\* ---------------------------------------------------------------------------

EXTENDS Integers, Sequences, TLC

\* ---------------------------------------------------------------------------
\* CONSTANTS - System configuration
\* ---------------------------------------------------------------------------

CONSTANTS
    Wallets,           \* Set of wallet addresses
    MinDelay,          \* Minimum timelock delay (e.g., 24 hours = 24)
    MaxTime            \* Maximum time to simulate (for model checking bounds)

\* ---------------------------------------------------------------------------
\* VARIABLES - System state
\* ---------------------------------------------------------------------------

VARIABLES
    currentTime,       \* Current blockchain time
    timelockEnabled,   \* Set of wallets with timelock enabled
    userDelay,         \* Function: wallet -> delay setting
    queuedTxs,         \* Queued transactions: [wallet, amount, queueTime, txId]
    executedTxs,       \* Set of executed tx IDs
    nextTxId           \* Counter for unique tx IDs

vars == <<currentTime, timelockEnabled, userDelay, queuedTxs, executedTxs, nextTxId>>

\* ---------------------------------------------------------------------------
\* TYPE INVARIANT
\* ---------------------------------------------------------------------------

TypeOK ==
    /\ currentTime \in 0..MaxTime
    /\ timelockEnabled \subseteq Wallets
    /\ executedTxs \subseteq Nat
    /\ nextTxId \in Nat

\* ---------------------------------------------------------------------------
\* INITIAL STATE
\* ---------------------------------------------------------------------------

Init ==
    /\ currentTime = 0
    /\ timelockEnabled = {}
    /\ userDelay = [w \in Wallets |-> MinDelay]  \* Default to minimum
    /\ queuedTxs = <<>>
    /\ executedTxs = {}
    /\ nextTxId = 1

\* ---------------------------------------------------------------------------
\* ACTIONS
\* ---------------------------------------------------------------------------

\* Enable timelock for a wallet
EnableTimeLock(wallet) ==
    /\ wallet \in Wallets
    /\ wallet \notin timelockEnabled
    /\ timelockEnabled' = timelockEnabled \union {wallet}
    /\ UNCHANGED <<currentTime, userDelay, queuedTxs, executedTxs, nextTxId>>

\* Set delay for a wallet (must be >= MinDelay)
SetDelay(wallet, delay) ==
    /\ wallet \in timelockEnabled
    /\ delay >= MinDelay
    /\ userDelay' = [userDelay EXCEPT ![wallet] = delay]
    /\ UNCHANGED <<currentTime, timelockEnabled, queuedTxs, executedTxs, nextTxId>>

\* Queue a transaction (starts the timelock countdown)
QueueTransaction(wallet, amount) ==
    /\ wallet \in timelockEnabled
    /\ amount > 0
    /\ Len(queuedTxs) < 5  \* Limit for model checking
    /\ queuedTxs' = Append(queuedTxs, [
           wallet |-> wallet,
           amount |-> amount,
           queueTime |-> currentTime,
           unlockTime |-> currentTime + userDelay[wallet],
           txId |-> nextTxId
       ])
    /\ nextTxId' = nextTxId + 1
    /\ UNCHANGED <<currentTime, timelockEnabled, userDelay, executedTxs>>

\* Execute a queued transaction (only if delay has passed)
ExecuteTransaction(txId) ==
    /\ \E i \in 1..Len(queuedTxs) : 
        /\ queuedTxs[i].txId = txId
        /\ currentTime >= queuedTxs[i].unlockTime    \* CRITICAL: Must wait!
        /\ txId \notin executedTxs
    /\ executedTxs' = executedTxs \union {txId}
    /\ UNCHANGED <<currentTime, timelockEnabled, userDelay, queuedTxs, nextTxId>>

\* Time advances (simulates blockchain time progression)
Tick ==
    /\ currentTime < MaxTime
    /\ currentTime' = currentTime + 1
    /\ UNCHANGED <<timelockEnabled, userDelay, queuedTxs, executedTxs, nextTxId>>

\* Allow system to halt
Halt == UNCHANGED vars

\* ---------------------------------------------------------------------------
\* NEXT STATE
\* ---------------------------------------------------------------------------

\* Small amount set for model checking
Amounts == {1}
Delays == {MinDelay, MinDelay + 1}

Next ==
    \/ \E w \in Wallets : EnableTimeLock(w)
    \/ \E w \in Wallets, d \in Delays : SetDelay(w, d)
    \/ \E w \in Wallets, a \in Amounts : QueueTransaction(w, a)
    \/ \E id \in 1..nextTxId : ExecuteTransaction(id)
    \/ Tick
    \/ Halt

\* ---------------------------------------------------------------------------
\* SAFETY PROPERTIES - THE CRITICAL INVARIANTS
\* ---------------------------------------------------------------------------

\* Every executed transaction respected the minimum delay
MinDelayEnforced ==
    \A txId \in executedTxs :
        \E i \in 1..Len(queuedTxs) :
            /\ queuedTxs[i].txId = txId
            /\ queuedTxs[i].unlockTime - queuedTxs[i].queueTime >= MinDelay

\* No transaction can execute before its unlock time
NoEarlyExecution ==
    \A txId \in executedTxs :
        \E i \in 1..Len(queuedTxs) :
            /\ queuedTxs[i].txId = txId
            /\ currentTime >= queuedTxs[i].unlockTime

\* User delays are always >= MinDelay
DelayNeverReduced ==
    \A w \in timelockEnabled : userDelay[w] >= MinDelay

\* ---------------------------------------------------------------------------
\* SPECIFICATION
\* ---------------------------------------------------------------------------

Spec == Init /\ [][Next]_vars

============================================================================
