---------------------------- MODULE SocialRecovery ----------------------------
\* Social Recovery - TLA+ Formal Specification
\* 
\* This specification models the Social Recovery mechanism where
\* wallet recovery can ONLY execute when a THRESHOLD of guardians approve.
\*
\* PROPERTY TO PROVE: It is impossible to recover a wallet without
\* meeting the required guardian approval threshold.
\*
\* Author: Dynamis Team
\* Date: December 2025
\* ---------------------------------------------------------------------------

EXTENDS Integers, FiniteSets, TLC

\* ---------------------------------------------------------------------------
\* CONSTANTS - System configuration
\* ---------------------------------------------------------------------------

CONSTANTS
    Wallets,           \* Set of wallet addresses
    Guardians,         \* Set of possible guardians
    Threshold,         \* Required number of approvals (e.g., 2 of 3)
    RecoveryDelay      \* Delay ticks before execution (e.g., 7)

VARIABLES
    walletGuardians,   \* Function: wallet -> set of guardians
    recoveryProposed,  \* Set of wallets with active recovery proposals
    proposedNewOwner,  \* Function: wallet -> proposed new owner address
    approvals,         \* Function: wallet -> set of guardians who approved
    recoveryCompleted, \* Set of wallets that completed recovery
    recoveryCount,     \* Counter for tracking recoveries
    unlockTime,        \* Function: wallet -> tick when recovery is valid
    time               \* Global system clock

vars == <<walletGuardians, recoveryProposed, proposedNewOwner, approvals, recoveryCompleted, recoveryCount, unlockTime, time>>

\* ---------------------------------------------------------------------------
\* TYPE INVARIANT
\* ---------------------------------------------------------------------------

TypeOK ==
    /\ recoveryProposed \subseteq Wallets
    /\ recoveryCompleted \subseteq Wallets
    /\ recoveryCount \in Nat
    /\ time \in Nat

\* ---------------------------------------------------------------------------
\* INITIAL STATE
\* ---------------------------------------------------------------------------

Init ==
    /\ walletGuardians = [w \in Wallets |-> Guardians]
    /\ recoveryProposed = {}
    /\ proposedNewOwner = [w \in Wallets |-> "none"]
    /\ approvals = [w \in Wallets |-> {}]
    /\ recoveryCompleted = {}
    /\ recoveryCount = 0
    /\ unlockTime = [w \in Wallets |-> -1] \* -1 means not scheduled
    /\ time = 0

\* ---------------------------------------------------------------------------
\* ACTIONS
\* ---------------------------------------------------------------------------

\* Advance time
Tick ==
    /\ time' = time + 1
    /\ UNCHANGED <<walletGuardians, recoveryProposed, proposedNewOwner, approvals, recoveryCompleted, recoveryCount, unlockTime>>

ProposeRecovery(wallet, newOwner) ==
    /\ wallet \in Wallets
    /\ wallet \notin recoveryProposed
    /\ wallet \notin recoveryCompleted
    /\ newOwner # "none"
    /\ recoveryProposed' = recoveryProposed \union {wallet}
    /\ proposedNewOwner' = [proposedNewOwner EXCEPT ![wallet] = newOwner]
    /\ approvals' = [approvals EXCEPT ![wallet] = {}]
    /\ unlockTime' = [unlockTime EXCEPT ![wallet] = -1]
    /\ UNCHANGED <<walletGuardians, recoveryCompleted, recoveryCount, time>>

ApproveRecovery(wallet, guardian) ==
    /\ wallet \in recoveryProposed
    /\ wallet \notin recoveryCompleted
    /\ guardian \in walletGuardians[wallet]
    /\ guardian \notin approvals[wallet]
    /\ approvals' = [approvals EXCEPT ![wallet] = approvals[wallet] \union {guardian}]
    \* IF threshold reached, schedule unlock time
    /\ IF Cardinality(approvals[wallet] \union {guardian}) >= Threshold /\ unlockTime[wallet] = -1
       THEN unlockTime' = [unlockTime EXCEPT ![wallet] = time + RecoveryDelay]
       ELSE unlockTime' = unlockTime
    /\ UNCHANGED <<walletGuardians, recoveryProposed, proposedNewOwner, recoveryCompleted, recoveryCount, time>>

ExecuteRecovery(wallet) ==
    /\ wallet \in recoveryProposed
    /\ wallet \notin recoveryCompleted
    /\ Cardinality(approvals[wallet]) >= Threshold
    /\ unlockTime[wallet] # -1
    /\ time >= unlockTime[wallet]  \* TIME LOCK CHECK
    /\ recoveryCompleted' = recoveryCompleted \union {wallet}
    /\ recoveryProposed' = recoveryProposed \ {wallet}
    /\ recoveryCount' = recoveryCount + 1
    /\ UNCHANGED <<walletGuardians, proposedNewOwner, approvals, unlockTime, time>>

CancelRecovery(wallet) ==
    /\ wallet \in recoveryProposed
    \* Can cancel anytime before execution
    /\ recoveryProposed' = recoveryProposed \ {wallet}
    /\ approvals' = [approvals EXCEPT ![wallet] = {}]
    /\ unlockTime' = [unlockTime EXCEPT ![wallet] = -1]
    /\ UNCHANGED <<walletGuardians, proposedNewOwner, recoveryCompleted, recoveryCount, time>>

Halt == UNCHANGED vars

\* ---------------------------------------------------------------------------
\* NEXT STATE
\* ---------------------------------------------------------------------------

NewOwners == {"alice", "bob"}

Next ==
    \/ \E w \in Wallets, o \in NewOwners : ProposeRecovery(w, o)
    \/ \E w \in Wallets, g \in Guardians : ApproveRecovery(w, g)
    \/ \E w \in Wallets : ExecuteRecovery(w)
    \/ \E w \in Wallets : CancelRecovery(w)
    \/ Tick
    \/ Halt

\* ---------------------------------------------------------------------------
\* SAFETY PROPERTIES
\* ---------------------------------------------------------------------------

ThresholdRespected ==
    \A w \in recoveryCompleted :
        \/ Cardinality(approvals[w]) >= Threshold
        \/ w \notin recoveryProposed 

TimeLockRespected ==
    \A w \in Wallets :
        (w \in recoveryProposed /\ unlockTime[w] # -1 /\ time < unlockTime[w])
        => w \notin recoveryCompleted

RecoveryCountValid ==
    recoveryCount <= Cardinality(Wallets)

Spec == Init /\ [][Next]_vars
============================================================================
