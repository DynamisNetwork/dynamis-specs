------------------------ MODULE Escrow ------------------------
(*
 * TLA+ Specification for AgentMarketplaceContract Escrow
 * 
 * Models the escrow lifecycle: Create -> Complete/Dispute -> Release/Refund
 * Verifies Conservation of Funds through all states.
 *)

EXTENDS Integers, FiniteSets, TLC

CONSTANTS 
    ACCOUNTS,       \* Set of account IDs
    INITIAL_BAL,    \* Initial balance for each account
    Buyer,          \* Buyer account ID
    Seller,         \* Seller account ID  
    EscrowAccount   \* Escrow account ID

VARIABLES 
    balance,        \* balance[acc] -> Int
    escrowState,    \* "None" | "Locked" | "Completed" | "Disputed"
    escrowAmount,   \* Amount locked in escrow
    pc              \* Program counter for transaction process

vars == <<balance, escrowState, escrowAmount, pc>>

Init == 
    /\ balance = [a \in ACCOUNTS |-> INITIAL_BAL]
    /\ escrowState = "None"
    /\ escrowAmount = 0
    /\ pc = "Idle"

\* Step 1: Buyer locks funds into escrow
LockFunds(amount) ==
    /\ pc = "Idle"
    /\ escrowState = "None"
    /\ balance[Buyer] >= amount
    /\ escrowAmount' = amount
    /\ balance' = [balance EXCEPT 
        ![Buyer] = @ - amount,
        ![EscrowAccount] = @ + amount]
    /\ escrowState' = "Locked"
    /\ pc' = "Locked"

\* Step 2a: Complete Service - Release to Seller (Two-step vulnerable version)
ReleaseToSeller_Step1 ==
    /\ pc = "Locked"
    /\ escrowState = "Locked"
    \* Deduct from escrow
    /\ balance' = [balance EXCEPT ![EscrowAccount] = @ - escrowAmount]
    /\ pc' = "Releasing"
    /\ UNCHANGED <<escrowState, escrowAmount>>

ReleaseToSeller_Step2 ==
    /\ pc = "Releasing"
    \* Credit to seller
    /\ balance' = [balance EXCEPT ![Seller] = @ + escrowAmount]
    /\ escrowState' = "Completed"
    /\ escrowAmount' = 0
    /\ pc' = "Done"

\* Step 2b: Dispute - Refund to Buyer (Two-step vulnerable version)
RefundToBuyer_Step1 ==
    /\ pc = "Locked"
    /\ escrowState = "Locked"
    \* Deduct from escrow
    /\ balance' = [balance EXCEPT ![EscrowAccount] = @ - escrowAmount]
    /\ pc' = "Refunding"
    /\ UNCHANGED <<escrowState, escrowAmount>>

RefundToBuyer_Step2 ==
    /\ pc = "Refunding"
    \* Credit to buyer
    /\ balance' = [balance EXCEPT ![Buyer] = @ + escrowAmount]
    /\ escrowState' = "Disputed"
    /\ escrowAmount' = 0
    /\ pc' = "Done"

Next == 
    \/ LockFunds(50)
    \/ ReleaseToSeller_Step1
    \/ ReleaseToSeller_Step2
    \/ RefundToBuyer_Step1
    \/ RefundToBuyer_Step2

Spec == Init /\ [][Next]_vars

\* Helper for SUM
RECURSIVE RecursiveSum(_)
RecursiveSum(set) == 
    IF set = {} THEN 0
    ELSE LET x == CHOOSE x \in set : TRUE
         IN balance[x] + RecursiveSum(set \ {x})

\* Invariant: Total Supply must remain constant
ConservationOfFunds == 
    RecursiveSum(ACCOUNTS) = (Cardinality(ACCOUNTS) * INITIAL_BAL)

\* Invariant: Escrow account balance matches escrowAmount when locked
EscrowConsistency ==
    escrowState = "Locked" => balance[EscrowAccount] = (INITIAL_BAL + escrowAmount)

=============================================================================
