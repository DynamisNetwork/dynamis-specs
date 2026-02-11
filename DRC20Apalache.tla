---------------------------- MODULE DRC20Apalache ----------------------------
(* 
 * DRC-20 Token - APALACHE Compatible
 * With type annotations for symbolic model checking
 *)

EXTENDS Integers, FiniteSets

CONSTANTS
    \* @type: Set(Str);
    Accounts,
    \* @type: Int;
    TotalSupply

ASSUME TotalSupply > 0

VARIABLES
    \* @type: Str -> Int;
    balances,
    \* @type: Set(Int);
    completedTransfers,
    \* @type: Int;
    nextTransferId

vars == <<balances, completedTransfers, nextTransferId>>

-----------------------------------------------------------------------------
(* TYPE INVARIANT *)

TypeOK ==
    /\ \A a \in Accounts : balances[a] >= 0
    /\ nextTransferId >= 1

-----------------------------------------------------------------------------
(* INITIAL STATE - first account gets all tokens *)

Init ==
    /\ balances = [a \in Accounts |-> 
           IF a = CHOOSE x \in Accounts : TRUE 
           THEN TotalSupply 
           ELSE 0]
    /\ completedTransfers = {}
    /\ nextTransferId = 1

-----------------------------------------------------------------------------
(* No recursive helpers needed - invariants check balance properties directly *)

-----------------------------------------------------------------------------
(* ACTIONS *)

\* @type: (Str, Str, Int) => Bool;
Transfer(from, to, amount) ==
    /\ from \in Accounts
    /\ to \in Accounts
    /\ from # to
    /\ amount > 0
    /\ amount <= balances[from]
    /\ balances' = [balances EXCEPT 
           ![from] = balances[from] - amount,
           ![to] = balances[to] + amount]
    /\ completedTransfers' = completedTransfers \union {nextTransferId}
    /\ nextTransferId' = nextTransferId + 1

-----------------------------------------------------------------------------
(* NEXT STATE *)

Amounts == {1, 5}

Next ==
    \/ \E f \in Accounts, t \in Accounts, a \in Amounts : Transfer(f, t, a)
    \/ UNCHANGED vars

-----------------------------------------------------------------------------
(* SAFETY PROPERTIES *)

\* No account can have negative balance
NoNegativeBalance ==
    \A a \in Accounts : balances[a] >= 0

-----------------------------------------------------------------------------
Spec == Init /\ [][Next]_vars

=============================================================================
