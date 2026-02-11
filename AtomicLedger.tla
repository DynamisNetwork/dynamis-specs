------------------------ MODULE AtomicLedger ------------------------
(*
 * TLA+ Specification for AtomicLedger
 * 
 * Proves that a single-lock, double-entry accounting ledger
 * guarantees Conservation of Funds for ALL operations.
 *)

EXTENDS Integers, FiniteSets, TLC

CONSTANTS 
    ACCOUNTS,       \* Set of account IDs
    INITIAL_BAL,    \* Initial balance for each account
    INITIAL_SUPPLY  \* Total initial supply (should equal ACCOUNTS * INITIAL_BAL)

VARIABLES 
    balance,        \* balance[acc] -> Int
    totalSupply,    \* Tracked total supply (for mints/burns)
    pc              \* Program counter (to model atomic vs non-atomic)

vars == <<balance, totalSupply, pc>>

\* All operations are ATOMIC (single step, no intermediate state)

Init == 
    /\ balance = [a \in ACCOUNTS |-> INITIAL_BAL]
    /\ totalSupply = INITIAL_SUPPLY
    /\ pc = "Idle"

\* ATOMIC TRANSFER: from -> to (returns to Idle in same step)
AtomicTransfer(from, to, amount) ==
    /\ pc = "Idle"
    /\ from /= to
    /\ balance[from] >= amount
    /\ amount > 0
    /\ balance' = [balance EXCEPT 
        ![from] = @ - amount,
        ![to] = @ + amount]
    /\ UNCHANGED <<totalSupply, pc>>

\* ATOMIC MINT: Create new tokens (increases supply)
AtomicMint(to, amount) ==
    /\ pc = "Idle"
    /\ amount > 0
    /\ balance' = [balance EXCEPT ![to] = @ + amount]
    /\ totalSupply' = totalSupply + amount
    /\ UNCHANGED <<pc>>

\* ATOMIC BURN: Destroy tokens (decreases supply)
AtomicBurn(from, amount) ==
    /\ pc = "Idle"
    /\ balance[from] >= amount
    /\ amount > 0
    /\ balance' = [balance EXCEPT ![from] = @ - amount]
    /\ totalSupply' = totalSupply - amount
    /\ UNCHANGED <<pc>>

Next == 
    \/ \E from, to \in ACCOUNTS : AtomicTransfer(from, to, 50)
    \/ \E to \in ACCOUNTS : AtomicMint(to, 10)
    \/ \E from \in ACCOUNTS : AtomicBurn(from, 10)

Spec == Init /\ [][Next]_vars

\* Helper for SUM
RECURSIVE RecursiveSum(_)
RecursiveSum(set) == 
    IF set = {} THEN 0
    ELSE LET x == CHOOSE x \in set : TRUE
         IN balance[x] + RecursiveSum(set \ {x})

\* INVARIANT: Sum of all balances ALWAYS equals tracked total supply
ConservationOfFunds == 
    RecursiveSum(ACCOUNTS) = totalSupply

\* INVARIANT: No account ever goes negative
NoNegativeBalances ==
    \A a \in ACCOUNTS : balance[a] >= 0

=============================================================================
