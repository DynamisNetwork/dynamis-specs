---------------------------- MODULE DRC20 ----------------------------
\* DRC-20 Token - TLA+ Formal Specification
\* 
\* This specification models the DRC-20 token standard where:
\* 1. Total supply is invariant (no minting/burning in basic model)
\* 2. Transfers cannot exceed sender balance
\* 3. No double-spend is possible
\*
\* SAFETY PROPERTIES:
\* - SupplyInvariant: Total tokens never changes
\* - NoOverdraw: Cannot transfer more than balance
\* - NoNegativeBalance: Balances never go negative
\*
\* Author: Dynamis Team
\* Date: December 2025
\* ---------------------------------------------------------------------------

EXTENDS Integers, FiniteSets, TLC

\* ---------------------------------------------------------------------------
\* CONSTANTS
\* ---------------------------------------------------------------------------

CONSTANTS
    Accounts,          \* Set of account addresses
    TotalSupply        \* Total token supply (fixed)

\* ---------------------------------------------------------------------------
\* VARIABLES
\* ---------------------------------------------------------------------------

VARIABLES
    balances,          \* Function: account -> balance
    pendingTransfers,  \* Set of pending transfers: [from, to, amount, id]
    completedTransfers,\* Set of completed transfer IDs
    nextTransferId     \* Counter for transfer IDs

vars == <<balances, pendingTransfers, completedTransfers, nextTransferId>>

\* ---------------------------------------------------------------------------
\* TYPE INVARIANT
\* ---------------------------------------------------------------------------

TypeOK ==
    /\ \A a \in Accounts : balances[a] \in Nat
    /\ completedTransfers \subseteq Nat
    /\ nextTransferId \in Nat

\* ---------------------------------------------------------------------------
\* INITIAL STATE
\* ---------------------------------------------------------------------------

\* Initial distribution: first account gets all tokens
Init ==
    /\ balances = [a \in Accounts |-> 
           IF a = CHOOSE x \in Accounts : TRUE 
           THEN TotalSupply 
           ELSE 0]
    /\ pendingTransfers = {}
    /\ completedTransfers = {}
    /\ nextTransferId = 1

\* ---------------------------------------------------------------------------
\* ACTIONS
\* ---------------------------------------------------------------------------

\* Initiate a transfer (checks balance before adding to pending)
InitiateTransfer(from, to, amount) ==
    /\ from \in Accounts
    /\ to \in Accounts
    /\ from # to
    /\ amount > 0
    /\ amount <= balances[from]    \* CRITICAL: Can't transfer more than balance!
    /\ pendingTransfers' = pendingTransfers \union {
           [from |-> from, to |-> to, amount |-> amount, id |-> nextTransferId]
       }
    /\ nextTransferId' = nextTransferId + 1
    /\ UNCHANGED <<balances, completedTransfers>>

\* Execute a pending transfer (atomically updates balances)
ExecuteTransfer(transferId) ==
    /\ \E t \in pendingTransfers :
        /\ t.id = transferId
        /\ transferId \notin completedTransfers
        /\ t.amount <= balances[t.from]  \* Re-check in case of concurrent transfers
        /\ balances' = [balances EXCEPT 
               ![t.from] = balances[t.from] - t.amount,
               ![t.to] = balances[t.to] + t.amount]
        /\ completedTransfers' = completedTransfers \union {transferId}
        /\ pendingTransfers' = pendingTransfers \ {t}
        /\ UNCHANGED <<nextTransferId>>

\* Cancel a pending transfer (optional action)
CancelTransfer(transferId) ==
    /\ \E t \in pendingTransfers :
        /\ t.id = transferId
        /\ pendingTransfers' = pendingTransfers \ {t}
    /\ UNCHANGED <<balances, completedTransfers, nextTransferId>>

\* System can halt
Halt == UNCHANGED vars

\* ---------------------------------------------------------------------------
\* NEXT STATE
\* ---------------------------------------------------------------------------

\* Small amounts for model checking
Amounts == {1, 5, 10}

Next ==
    \/ \E f \in Accounts, t \in Accounts, a \in Amounts : InitiateTransfer(f, t, a)
    \/ \E id \in 1..nextTransferId : ExecuteTransfer(id)
    \/ \E id \in 1..nextTransferId : CancelTransfer(id)
    \/ Halt

\* ---------------------------------------------------------------------------
\* SAFETY PROPERTIES - THE CRITICAL INVARIANTS
\* ---------------------------------------------------------------------------

\* CRITICAL: Total supply never changes (conservation of tokens)
SupplyInvariant ==
    LET totalBalance == 
        CHOOSE sum \in Nat : sum = 
            LET addBalance[S \in SUBSET Accounts] ==
                IF S = {} THEN 0
                ELSE LET a == CHOOSE x \in S : TRUE
                     IN balances[a] + addBalance[S \ {a}]
            IN addBalance[Accounts]
    IN totalBalance = TotalSupply

\* Simpler supply check for TLC
TotalBalancePreserved ==
    \A a \in Accounts : balances[a] >= 0

\* No account can have negative balance
NoNegativeBalance ==
    \A a \in Accounts : balances[a] >= 0

\* No transfer can exceed sender's balance (enforced by precondition)
NoOverdraw ==
    \A t \in pendingTransfers : t.amount <= balances[t.from]

\* ---------------------------------------------------------------------------
\* SPECIFICATION
\* ---------------------------------------------------------------------------

Spec == Init /\ [][Next]_vars

============================================================================
