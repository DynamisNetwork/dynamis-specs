------------------------ MODULE AgentEconomicsApalache ------------------------
(* 
 * AgentEconomics - APALACHE Compatible
 * Agent solvency and execution safety
 *)

EXTENDS Integers, TLC

\* Hardcoded constants
Agents == {"a1", "a2"}
InitialBalance == 100
RentCost == 10
MaxSteps == 10

VARIABLES 
    \* @type: Str -> Int;
    balance,
    \* @type: Str -> Str;
    status,
    \* @type: Int;
    step

Vars == <<balance, status, step>>

-----------------------------------------------------------------------------
(* TYPE INVARIANT *)

TypeOK ==
    /\ step >= 0 /\ step <= MaxSteps
    /\ \A a \in Agents : status[a] \in {"idle", "running", "suspended"}

-----------------------------------------------------------------------------
(* INITIAL STATE *)

Init == 
    /\ balance = [a \in Agents |-> InitialBalance]
    /\ status = [a \in Agents |-> "idle"]
    /\ step = 0

-----------------------------------------------------------------------------
(* ACTIONS *)

\* @type: (Str) => Bool;
Deposit(a) ==
    /\ step < MaxSteps
    /\ balance' = [balance EXCEPT ![a] = @ + RentCost]
    /\ UNCHANGED <<status>>
    /\ step' = step + 1

\* @type: (Str) => Bool;
RunAgent(a) ==
    /\ step < MaxSteps
    /\ status[a] = "idle"
    /\ balance[a] >= RentCost
    /\ balance' = [balance EXCEPT ![a] = @ - RentCost]
    /\ status' = [status EXCEPT ![a] = "running"]
    /\ step' = step + 1

\* @type: (Str) => Bool;
FinishAgent(a) ==
    /\ status[a] = "running"
    /\ status' = [status EXCEPT ![a] = "idle"]
    /\ UNCHANGED <<balance>>
    /\ step' = step + 1

\* @type: (Str) => Bool;
SuspendAgent(a) ==
    /\ step < MaxSteps
    /\ balance[a] < RentCost
    /\ status' = [status EXCEPT ![a] = "suspended"]
    /\ UNCHANGED <<balance>>
    /\ step' = step + 1

Terminating ==
    /\ step >= MaxSteps
    /\ UNCHANGED Vars

-----------------------------------------------------------------------------
(* NEXT STATE *)

Next == 
    \/ \E a \in Agents : Deposit(a)
    \/ \E a \in Agents : RunAgent(a)
    \/ \E a \in Agents : FinishAgent(a)
    \/ \E a \in Agents : SuspendAgent(a)
    \/ Terminating

-----------------------------------------------------------------------------
(* SAFETY PROPERTIES *)

\* No insolvent agent should ever be in "running" state
SolvencySafety == 
    \A a \in Agents : (status[a] = "running") => (balance[a] >= 0)

-----------------------------------------------------------------------------
Spec == Init /\ [][Next]_Vars

=============================================================================
