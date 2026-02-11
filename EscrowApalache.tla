--------------------------- MODULE EscrowApalache ---------------------------
(* 
 * Escrow - APALACHE Compatible
 * With type annotations for symbolic model checking
 *)

EXTENDS Integers, FiniteSets, TLC

\* Hardcoded constants (Apalache config has issues with string constant assignments)
ACCOUNTS == {"buyer1", "seller1", "escrow"}
INITIAL_BAL == 100
Buyer == "buyer1"
Seller == "seller1"
EscrowAccount == "escrow"

VARIABLES 
    \* @type: Str -> Int;
    balance,
    \* @type: Str;
    escrowState,
    \* @type: Int;
    escrowAmount,
    \* @type: Str;
    pc

vars == <<balance, escrowState, escrowAmount, pc>>

-----------------------------------------------------------------------------
(* TYPE INVARIANT *)

TypeOK ==
    /\ escrowAmount >= 0
    /\ pc \in {"Idle", "Locked", "Releasing", "Refunding", "Done"}
    /\ escrowState \in {"None", "Locked", "Completed", "Disputed"}

-----------------------------------------------------------------------------
(* INITIAL STATE *)

Init == 
    /\ balance = [a \in ACCOUNTS |-> INITIAL_BAL]
    /\ escrowState = "None"
    /\ escrowAmount = 0
    /\ pc = "Idle"

-----------------------------------------------------------------------------
(* ACTIONS *)

\* @type: (Int) => Bool;
LockFunds(amount) ==
    /\ pc = "Idle"
    /\ escrowState = "None"
    /\ amount > 0
    /\ balance[Buyer] >= amount
    /\ escrowAmount' = amount
    /\ balance' = [balance EXCEPT 
        ![Buyer] = @ - amount,
        ![EscrowAccount] = @ + amount]
    /\ escrowState' = "Locked"
    /\ pc' = "Locked"

ReleaseToSeller_Step1 ==
    /\ pc = "Locked"
    /\ escrowState = "Locked"
    /\ balance' = [balance EXCEPT ![EscrowAccount] = @ - escrowAmount]
    /\ pc' = "Releasing"
    /\ UNCHANGED <<escrowState, escrowAmount>>

ReleaseToSeller_Step2 ==
    /\ pc = "Releasing"
    /\ balance' = [balance EXCEPT ![Seller] = @ + escrowAmount]
    /\ escrowState' = "Completed"
    /\ escrowAmount' = 0
    /\ pc' = "Done"

RefundToBuyer_Step1 ==
    /\ pc = "Locked"
    /\ escrowState = "Locked"
    /\ balance' = [balance EXCEPT ![EscrowAccount] = @ - escrowAmount]
    /\ pc' = "Refunding"
    /\ UNCHANGED <<escrowState, escrowAmount>>

RefundToBuyer_Step2 ==
    /\ pc = "Refunding"
    /\ balance' = [balance EXCEPT ![Buyer] = @ + escrowAmount]
    /\ escrowState' = "Disputed"
    /\ escrowAmount' = 0
    /\ pc' = "Done"

-----------------------------------------------------------------------------
(* NEXT STATE *)

Next == 
    \/ LockFunds(50)
    \/ ReleaseToSeller_Step1
    \/ ReleaseToSeller_Step2
    \/ RefundToBuyer_Step1
    \/ RefundToBuyer_Step2
    \/ UNCHANGED vars

-----------------------------------------------------------------------------
(* SAFETY PROPERTIES *)

\* Escrow account matches escrowAmount when locked
EscrowConsistency ==
    escrowState = "Locked" => balance[EscrowAccount] = (INITIAL_BAL + escrowAmount)

\* No negative balances
NoNegativeBalances ==
    \A a \in ACCOUNTS : balance[a] >= 0

-----------------------------------------------------------------------------
Spec == Init /\ [][Next]_vars

=============================================================================
