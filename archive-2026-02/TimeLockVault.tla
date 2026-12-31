------------------------ MODULE TimeLockVault ------------------------
(*
 * TLA+ Specification for TimeLockVault
 * 
 * Models the vault lifecycle: Lock -> Wait -> Release
 * Verifies funds cannot be lost during release.
 *)

EXTENDS Integers, FiniteSets, TLC

CONSTANTS 
    ACCOUNTS,       \* Set of account IDs
    INITIAL_BAL,    \* Initial balance for each account
    Sender,         \* Sender account ID
    Recipient,      \* Recipient account ID  
    VaultAccount    \* Vault account ID

VARIABLES 
    balance,        \* balance[acc] -> Int
    vaultState,     \* "None" | "Locked" | "Releasing" | "Released"
    lockedAmount,   \* Amount locked in vault
    pc              \* Program counter

vars == <<balance, vaultState, lockedAmount, pc>>

Init == 
    /\ balance = [a \in ACCOUNTS |-> INITIAL_BAL]
    /\ vaultState = "None"
    /\ lockedAmount = 0
    /\ pc = "Idle"

\* Step 1: Lock funds in vault
LockFunds(amount) ==
    /\ pc = "Idle"
    /\ vaultState = "None"
    /\ balance[Sender] >= amount
    /\ lockedAmount' = amount
    /\ balance' = [balance EXCEPT 
        ![Sender] = @ - amount,
        ![VaultAccount] = @ + amount]
    /\ vaultState' = "Locked"
    /\ pc' = "Locked"

\* Step 2: Release - Two-step (Vulnerable)
Release_Step1 ==
    /\ pc = "Locked"
    /\ vaultState = "Locked"
    \* Deduct from vault
    /\ balance' = [balance EXCEPT ![VaultAccount] = @ - lockedAmount]
    /\ vaultState' = "Releasing"
    /\ pc' = "Releasing"
    /\ UNCHANGED <<lockedAmount>>

Release_Step2 ==
    /\ pc = "Releasing"
    /\ vaultState = "Releasing"
    \* Credit to recipient
    /\ balance' = [balance EXCEPT ![Recipient] = @ + lockedAmount]
    /\ vaultState' = "Released"
    /\ lockedAmount' = 0
    /\ pc' = "Done"

\* Cancel (Refund to Sender) - Also two-step
Cancel_Step1 ==
    /\ pc = "Locked"
    /\ vaultState = "Locked"
    /\ balance' = [balance EXCEPT ![VaultAccount] = @ - lockedAmount]
    /\ vaultState' = "Cancelling"
    /\ pc' = "Cancelling"
    /\ UNCHANGED <<lockedAmount>>

Cancel_Step2 ==
    /\ pc = "Cancelling"
    /\ balance' = [balance EXCEPT ![Sender] = @ + lockedAmount]
    /\ vaultState' = "None"
    /\ lockedAmount' = 0
    /\ pc' = "Idle"

Next == 
    \/ LockFunds(50)
    \/ Release_Step1
    \/ Release_Step2
    \/ Cancel_Step1
    \/ Cancel_Step2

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

=============================================================================
