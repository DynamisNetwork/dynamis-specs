------------------------ MODULE TokenTransfer ------------------------
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS 
    ACCOUNTS,       \* Set of account IDs (e.g. {"A", "B"})
    INITIAL_BAL     \* Initial balance for each account

VARIABLES 
    balance,        \* balance[acc] -> Int
    pc,             \* Program counter for each transaction process
    transferAmt     \* Amount being transferred in current process

vars == <<balance, pc, transferAmt>>

\* Process states
Transactions == {"T1"} \* Single transaction for simplicity in demonstrating atomicity

Init == 
    /\ balance = [a \in ACCOUNTS |-> INITIAL_BAL]
    /\ pc = [t \in Transactions |-> "Idle"]
    /\ transferAmt = [t \in Transactions |-> 0]

\* Step 1: Check balance and Deduct (Sender)
Deduct(t, sender, recipient, amount) ==
    /\ pc[t] = "Idle"
    /\ balance[sender] >= amount
    /\ transferAmt' = [transferAmt EXCEPT ![t] = amount]
    /\ balance' = [balance EXCEPT ![sender] = @ - amount]
    /\ pc' = [pc EXCEPT ![t] = "Deduced"]

\* Step 2: Credit (Recipient)
Credit(t, sender, recipient) ==
    /\ pc[t] = "Deduced"
    /\ balance' = [balance EXCEPT ![recipient] = @ + transferAmt[t]]
    /\ pc' = [pc EXCEPT ![t] = "Done"]
    /\ UNCHANGED <<transferAmt>>

\* Next state transition
Next == 
    \E t \in Transactions :
        \E s, r \in ACCOUNTS : 
            (s /= r) /\ (Deduct(t, s, r, 10) \/ Credit(t, s, r))

Spec == Init /\ [][Next]_vars

\* Helper for SUM
RECURSIVE RecursiveSum(_)
RecursiveSum(set) == 
    IF set = {} THEN 0
    ELSE LET x == CHOOSE x \in set : TRUE
         IN balance[x] + RecursiveSum(set \ {x})

\* Invariant: Total Supply must remain constant
\* Refined Invariant using RecursiveSum
ConservationOfFunds == 
    RecursiveSum(ACCOUNTS) = (Cardinality(ACCOUNTS) * INITIAL_BAL)

=============================================================================
