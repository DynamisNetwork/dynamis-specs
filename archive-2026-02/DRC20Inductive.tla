---------------------------- MODULE DRC20Inductive ----------------------------
\* DRC-20 Token - INDUCTIVE INVARIANT PROOF
\* 
\* THEOREM: NoNegativeBalance holds for ALL reachable states
\*
\* Proof:
\*   Base: Init ⟹ NoNegativeBalance (all balances ≥ 0)
\*   Step: ExecuteTransfer requires amount ≤ balances[from]
\*         Therefore: balances'[from] = balances[from] - amount ≥ 0
\*         And: balances'[to] = balances[to] + amount ≥ 0
\*
\* Author: Dynamis Team
\* ---------------------------------------------------------------------------

EXTENDS Integers, FiniteSets, TLC

CONSTANTS Accounts, TotalSupply

VARIABLES
    balances, pendingTransfers, completedTransfers, nextTransferId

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

InitiateTransfer(from, to, amount) ==
    /\ from \in Accounts
    /\ to \in Accounts
    /\ from # to
    /\ amount > 0
    /\ amount <= balances[from]
    /\ pendingTransfers' = pendingTransfers \union {
           [from |-> from, to |-> to, amount |-> amount, id |-> nextTransferId]
       }
    /\ nextTransferId' = nextTransferId + 1
    /\ UNCHANGED <<balances, completedTransfers>>

\* CRITICAL: balance check prevents overdraw
ExecuteTransfer(transferId) ==
    /\ \E t \in pendingTransfers :
        /\ t.id = transferId
        /\ transferId \notin completedTransfers
        /\ t.amount <= balances[t.from]  \* Re-check!
        /\ balances' = [balances EXCEPT 
               ![t.from] = balances[t.from] - t.amount,
               ![t.to] = balances[t.to] + t.amount]
        /\ completedTransfers' = completedTransfers \union {transferId}
        /\ pendingTransfers' = pendingTransfers \ {t}
        /\ UNCHANGED <<nextTransferId>>

CancelTransfer(transferId) ==
    /\ \E t \in pendingTransfers :
        /\ t.id = transferId
        /\ pendingTransfers' = pendingTransfers \ {t}
    /\ UNCHANGED <<balances, completedTransfers, nextTransferId>>

Halt == UNCHANGED vars

Amounts == {1}

Next ==
    \/ \E f \in Accounts, t \in Accounts, a \in Amounts : InitiateTransfer(f, t, a)
    \/ \E id \in 1..nextTransferId : ExecuteTransfer(id)
    \/ \E id \in 1..nextTransferId : CancelTransfer(id)
    \/ Halt

\* ---------------------------------------------------------------------------
\* THE INDUCTIVE INVARIANT
\* ---------------------------------------------------------------------------

NoNegativeBalance == \A a \in Accounts : balances[a] >= 0

\* ---------------------------------------------------------------------------
\* INDUCTIVE PROOF
\* ---------------------------------------------------------------------------

\* Base Case: Init sets balances[a] ∈ {0, TotalSupply}, both ≥ 0 ✓
\* 
\* Inductive Step:
\*   Only ExecuteTransfer modifies balances
\*   Precondition: t.amount <= balances[t.from]
\*   
\*   For t.from:
\*     balances'[t.from] = balances[t.from] - t.amount
\*     Since t.amount <= balances[t.from], we have balances'[t.from] >= 0 ✓
\*   
\*   For t.to:
\*     balances'[t.to] = balances[t.to] + t.amount
\*     Since balances[t.to] >= 0 and t.amount > 0, balances'[t.to] >= 0 ✓
\*   
\*   For all other accounts: UNCHANGED → preserved by IH ✓

InitImpliesInv == Init => NoNegativeBalance

IndInv == TypeOK /\ NoNegativeBalance

Spec == Init /\ [][Next]_vars

THEOREM SafetyTheorem == Spec => []NoNegativeBalance

============================================================================
