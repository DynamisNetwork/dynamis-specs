------------------------ MODULE Staking ------------------------
(*
 * TLA+ Specification for Stake Lock/Unlock
 * 
 * Models: Stake -> Locked -> Unstake (with delay) -> Unlocked
 * Verifies funds cannot be lost during staking operations.
 *)

EXTENDS Integers, FiniteSets, TLC

CONSTANTS 
    ACCOUNTS,       \* Set of account IDs
    INITIAL_BAL,    \* Initial balance for each account
    User,           \* User account
    StakePool       \* Staking pool account

VARIABLES 
    balance,        \* balance[acc] -> Int
    stakeState,     \* "None" | "Staked" | "Unstaking" | "Unlocked"
    stakedAmount,   \* Amount currently staked
    pc              \* Program counter

vars == <<balance, stakeState, stakedAmount, pc>>

Init == 
    /\ balance = [a \in ACCOUNTS |-> INITIAL_BAL]
    /\ stakeState = "None"
    /\ stakedAmount = 0
    /\ pc = "Idle"

\* Step 1: Stake funds
Stake(amount) ==
    /\ pc = "Idle"
    /\ stakeState = "None"
    /\ balance[User] >= amount
    /\ stakedAmount' = amount
    /\ balance' = [balance EXCEPT 
        ![User] = @ - amount,
        ![StakePool] = @ + amount]
    /\ stakeState' = "Staked"
    /\ pc' = "Staked"

\* Step 2: Unstake - Two-step (Vulnerable)
Unstake_Step1 ==
    /\ pc = "Staked"
    /\ stakeState = "Staked"
    \* Deduct from stake pool
    /\ balance' = [balance EXCEPT ![StakePool] = @ - stakedAmount]
    /\ stakeState' = "Unstaking"
    /\ pc' = "Unstaking"
    /\ UNCHANGED <<stakedAmount>>

Unstake_Step2 ==
    /\ pc = "Unstaking"
    /\ stakeState = "Unstaking"
    \* Credit back to user
    /\ balance' = [balance EXCEPT ![User] = @ + stakedAmount]
    /\ stakeState' = "Unlocked"
    /\ stakedAmount' = 0
    /\ pc' = "Done"

Next == 
    \/ Stake(50)
    \/ Unstake_Step1
    \/ Unstake_Step2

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
