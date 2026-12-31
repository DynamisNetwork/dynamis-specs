---------------------- MODULE SocialRecoveryInductive ----------------------
EXTENDS SocialRecovery, TLC

\* ---------------------------------------------------------------------------
\* INDUCTIVE INVARIANT
\* ---------------------------------------------------------------------------

\* The Inductive Invariant must:
\* 1. Imply TypeOK
\* 2. Imply Safety Properties
\* 3. Be closed under Next (Init => Inv, Inv /\ Next => Inv')

InductiveInvariant ==
    /\ TypeOK
    /\ ThresholdRespected
    /\ TimeLockRespected
    /\ RecoveryCountValid
    \* Consistency: If unlock is scheduled, we MUST have threshold approvals
    /\ \A w \in Wallets :
        (unlockTime[w] # -1) => (Cardinality(approvals[w]) >= Threshold)
    \* Consistency: If unlock is scheduled, it must be in the future relative to when it was set
    \* (Hard to prove generally without history, but we can assert it exists)
    /\ \A w \in Wallets :
         (unlockTime[w] # -1) => (unlockTime[w] \in Nat)

\* ---------------------------------------------------------------------------
\* GENERATOR FOR TLC (Finite State Enumeration)
\* ---------------------------------------------------------------------------

\* We must explicitly generate states that satisfy the Invariant for TLC to check.
\* We constrain the "infinite" types (Nat) to reasonable small bounds.

InductiveInit ==
    \* 1. Pick concrete values for all variables from finite sets
    /\ walletGuardians = [w \in Wallets |-> Guardians]
    /\ recoveryProposed \in SUBSET Wallets
    /\ proposedNewOwner \in [Wallets -> NewOwners \union {"none"}]
    /\ approvals \in [Wallets -> SUBSET Guardians]
    /\ recoveryCompleted \in SUBSET Wallets
    /\ recoveryCount \in 0..Cardinality(Wallets)
    /\ time \in 0..15
    /\ unlockTime \in [Wallets -> {-1} \union (0..25)]
    
    \* 2. Filter: Only keep states that satisfy the Inductive Invariant
    /\ InductiveInvariant

\* ---------------------------------------------------------------------------
\* PARAMETER CONSTRAINTS (for TLC)
\* ---------------------------------------------------------------------------

\* Limit time to avoid infinite state space search in checking loop
\* (Not needed for symbolic proof, but helps TLC find counterexamples if inductive property fails)
StateConstraint ==
    time < 20

=============================================================================
