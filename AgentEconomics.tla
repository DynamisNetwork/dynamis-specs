---------------------- MODULE AgentEconomics ----------------------
EXTENDS Integers, Sequences, TLC

CONSTANTS 
    Agents,         \* Set of Agent IDs
    InitialBalance, \* Initial balance for agents
    RentCost,       \* Cost per execution
    MaxSteps        \* Bounded model checking limit

VARIABLES 
    balance,        \* balance[a] -> Int
    status,         \* status[a] -> {"idle", "running", "suspended"}
    step            \* Counter to bound the model

Vars == <<balance, status, step>>

-------------------------------------------------------------------

(* Initial State *)
Init == 
    /\ balance = [a \in Agents |-> InitialBalance]
    /\ status = [a \in Agents |-> "idle"]
    /\ step = 0

(* Action: Deposit Funds *)
Deposit(a) ==
    /\ step < MaxSteps
    /\ balance' = [balance EXCEPT ![a] = @ + RentCost]
    /\ UNCHANGED <<status>>
    /\ step' = step + 1

(* Action: Scheduler attempts to run an Agent *)
(* Safety Check Logic: Only run if balance >= RentCost *)
RunAgent(a) ==
    /\ step < MaxSteps
    /\ status[a] = "idle"
    /\ balance[a] >= RentCost  \* The critical check
    /\ balance' = [balance EXCEPT ![a] = @ - RentCost]
    /\ status' = [status EXCEPT ![a] = "running"]
    /\ step' = step + 1

(* Action: Agent finishes execution *)
FinishAgent(a) ==
    /\ status[a] = "running"
    /\ status' = [status EXCEPT ![a] = "idle"]
    /\ UNCHANGED <<balance>>
    /\ step' = step + 1

(* Action: Suspend Insolvent Agent (Manual intervention or failure mode) *)
SuspendAgent(a) ==
    /\ step < MaxSteps
    /\ balance[a] < RentCost
    /\ status' = [status EXCEPT ![a] = "suspended"]
    /\ UNCHANGED <<balance>>
    /\ step' = step + 1

(* Terminating: Allow stuttering when max steps reached to avoid deadlock *)
Terminating ==
    /\ step >= MaxSteps
    /\ UNCHANGED Vars

-------------------------------------------------------------------

(* Next State Relation *)
Next == 
    \/ \E a \in Agents : Deposit(a)
    \/ \E a \in Agents : RunAgent(a)
    \/ \E a \in Agents : FinishAgent(a)
    \/ \E a \in Agents : SuspendAgent(a)
    \/ Terminating

-------------------------------------------------------------------

(* Invariant: No Insolvent Agent should ever be in "running" state *)
(* Note: This relies on the check in RunAgent being correct. *)
(* If RunAgent didn't check balance, this would fail. *)
SolvencySafety == 
    \A a \in Agents : (status[a] = "running") => (balance[a] >= 0)

(* Slightly stronger safety: If running, they MUST have paid, so previous balance was >= Rent *)
(* But we only track current balance. After payment, balance could be 0. *)
(* So balance >= 0 is the correct "No Debt" invariant. *)

(* Liveness: If an agent has money, it eventually runs? *)
(* This requires fairness conditions on RunAgent *)

Spec == Init /\ [][Next]_Vars

===================================================================
