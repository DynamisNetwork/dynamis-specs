--------------------------- MODULE StakingApalache ---------------------------
(* 
 * Staking - APALACHE Compatible
 * With type annotations for symbolic model checking
 *)

EXTENDS Integers, FiniteSets, TLC

\* Hardcoded constants (Apalache config has issues with string constant assignments)
ACCOUNTS == {"user1", "stakepool"}
INITIAL_BAL == 100
User == "user1"
StakePool == "stakepool"

VARIABLES 
    \* @type: Str -> Int;
    balance,
    \* @type: Str;
    stakeState,
    \* @type: Int;
    stakedAmount,
    \* @type: Str;
    pc

vars == <<balance, stakeState, stakedAmount, pc>>

-----------------------------------------------------------------------------
(* TYPE INVARIANT *)

TypeOK ==
    /\ stakedAmount >= 0
    /\ pc \in {"Idle", "Staked", "Unstaking", "Done"}
    /\ stakeState \in {"None", "Staked", "Unstaking", "Unlocked"}

-----------------------------------------------------------------------------
(* INITIAL STATE *)

Init == 
    /\ balance = [a \in ACCOUNTS |-> INITIAL_BAL]
    /\ stakeState = "None"
    /\ stakedAmount = 0
    /\ pc = "Idle"

-----------------------------------------------------------------------------
(* ACTIONS *)

\* @type: (Int) => Bool;
Stake(amount) ==
    /\ pc = "Idle"
    /\ stakeState = "None"
    /\ amount > 0
    /\ balance[User] >= amount
    /\ stakedAmount' = amount
    /\ balance' = [balance EXCEPT 
        ![User] = @ - amount,
        ![StakePool] = @ + amount]
    /\ stakeState' = "Staked"
    /\ pc' = "Staked"

Unstake_Step1 ==
    /\ pc = "Staked"
    /\ stakeState = "Staked"
    /\ balance' = [balance EXCEPT ![StakePool] = @ - stakedAmount]
    /\ stakeState' = "Unstaking"
    /\ pc' = "Unstaking"
    /\ UNCHANGED <<stakedAmount>>

Unstake_Step2 ==
    /\ pc = "Unstaking"
    /\ stakeState = "Unstaking"
    /\ balance' = [balance EXCEPT ![User] = @ + stakedAmount]
    /\ stakeState' = "Unlocked"
    /\ stakedAmount' = 0
    /\ pc' = "Done"

-----------------------------------------------------------------------------
(* NEXT STATE *)

Next == 
    \/ Stake(50)
    \/ Unstake_Step1
    \/ Unstake_Step2
    \/ UNCHANGED vars

-----------------------------------------------------------------------------
(* SAFETY PROPERTIES *)

\* No negative balances
NoNegativeBalances ==
    \A a \in ACCOUNTS : balance[a] >= 0

\* Stake pool matches staked amount when staked
StakePoolConsistency ==
    stakeState = "Staked" => balance[StakePool] = (INITIAL_BAL + stakedAmount)

-----------------------------------------------------------------------------
Spec == Init /\ [][Next]_vars

=============================================================================
