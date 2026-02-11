---------------------------- MODULE Sentinel ----------------------------
\* Sentinel Risk Assessment - TLA+ Formal Specification
\* 
\* This specification models the Sentinel pre-transaction threat detection where:
\* 1. Every transaction is assessed for risk BEFORE execution
\* 2. High-risk transactions trigger warnings and optional delays
\* 3. Users can override warnings (but it's logged)
\*
\* SAFETY PROPERTIES:
\* - AllTxsAssessed: No transaction executes without risk assessment
\* - HighRiskTriggersWarning: High-risk tx always gets flagged
\* - NoSilentHighRisk: High-risk cannot execute without acknowledgment
\*
\* Author: Dynamis Team
\* Date: December 2025
\* ---------------------------------------------------------------------------

EXTENDS Integers, FiniteSets, TLC

\* ---------------------------------------------------------------------------
\* CONSTANTS
\* ---------------------------------------------------------------------------

CONSTANTS
    Wallets,           \* Set of wallet addresses
    RiskLevels         \* Set of risk levels (e.g., {LOW, MEDIUM, HIGH})

\* ---------------------------------------------------------------------------
\* VARIABLES
\* ---------------------------------------------------------------------------

VARIABLES
    pendingTxs,        \* Set of pending transaction IDs
    assessedTxs,       \* Function: txId -> risk level
    warningShown,      \* Set of txIds where warning was shown
    acknowledged,      \* Set of txIds where user acknowledged warning
    executedTxs,       \* Set of executed transaction IDs
    nextTxId           \* Counter for tx IDs

vars == <<pendingTxs, assessedTxs, warningShown, acknowledged, executedTxs, nextTxId>>

\* ---------------------------------------------------------------------------
\* TYPE INVARIANT
\* ---------------------------------------------------------------------------

TypeOK ==
    /\ pendingTxs \subseteq Nat
    /\ warningShown \subseteq Nat
    /\ acknowledged \subseteq Nat
    /\ executedTxs \subseteq Nat
    /\ nextTxId \in Nat

\* Risk levels
LOW == "LOW"
MEDIUM == "MEDIUM"
HIGH == "HIGH"

\* ---------------------------------------------------------------------------
\* INITIAL STATE
\* ---------------------------------------------------------------------------

Init ==
    /\ pendingTxs = {}
    /\ assessedTxs = [t \in {} |-> LOW]  \* Empty function initially
    /\ warningShown = {}
    /\ acknowledged = {}
    /\ executedTxs = {}
    /\ nextTxId = 1

\* ---------------------------------------------------------------------------
\* ACTIONS
\* ---------------------------------------------------------------------------

\* Submit a new transaction for processing
SubmitTransaction(wallet) ==
    /\ wallet \in Wallets
    /\ pendingTxs' = pendingTxs \union {nextTxId}
    /\ nextTxId' = nextTxId + 1
    /\ UNCHANGED <<assessedTxs, warningShown, acknowledged, executedTxs>>

\* Sentinel assesses transaction risk (simulated as non-deterministic choice)
AssessRisk(txId, riskLevel) ==
    /\ txId \in pendingTxs
    /\ txId \notin DOMAIN assessedTxs
    /\ riskLevel \in RiskLevels
    /\ assessedTxs' = assessedTxs @@ (txId :> riskLevel)
    /\ UNCHANGED <<pendingTxs, warningShown, acknowledged, executedTxs, nextTxId>>

\* Show warning for high-risk transaction
ShowWarning(txId) ==
    /\ txId \in DOMAIN assessedTxs
    /\ assessedTxs[txId] = HIGH
    /\ txId \notin warningShown
    /\ warningShown' = warningShown \union {txId}
    /\ UNCHANGED <<pendingTxs, assessedTxs, acknowledged, executedTxs, nextTxId>>

\* User acknowledges warning
AcknowledgeWarning(txId) ==
    /\ txId \in warningShown
    /\ txId \notin acknowledged
    /\ acknowledged' = acknowledged \union {txId}
    /\ UNCHANGED <<pendingTxs, assessedTxs, warningShown, executedTxs, nextTxId>>

\* Execute a low/medium risk transaction (no acknowledgment needed)
ExecuteLowRiskTx(txId) ==
    /\ txId \in pendingTxs
    /\ txId \in DOMAIN assessedTxs
    /\ assessedTxs[txId] # HIGH           \* Not high risk
    /\ txId \notin executedTxs
    /\ executedTxs' = executedTxs \union {txId}
    /\ pendingTxs' = pendingTxs \ {txId}
    /\ UNCHANGED <<assessedTxs, warningShown, acknowledged, nextTxId>>

\* Execute a high-risk transaction (ONLY after acknowledgment!)
ExecuteHighRiskTx(txId) ==
    /\ txId \in pendingTxs
    /\ txId \in DOMAIN assessedTxs
    /\ assessedTxs[txId] = HIGH           \* Is high risk
    /\ txId \in acknowledged              \* CRITICAL: Must be acknowledged!
    /\ txId \notin executedTxs
    /\ executedTxs' = executedTxs \union {txId}
    /\ pendingTxs' = pendingTxs \ {txId}
    /\ UNCHANGED <<assessedTxs, warningShown, acknowledged, nextTxId>>

\* System can halt
Halt == UNCHANGED vars

\* ---------------------------------------------------------------------------
\* NEXT STATE
\* ---------------------------------------------------------------------------

Next ==
    \/ \E w \in Wallets : SubmitTransaction(w)
    \/ \E t \in 1..nextTxId, r \in RiskLevels : AssessRisk(t, r)
    \/ \E t \in 1..nextTxId : ShowWarning(t)
    \/ \E t \in 1..nextTxId : AcknowledgeWarning(t)
    \/ \E t \in 1..nextTxId : ExecuteLowRiskTx(t)
    \/ \E t \in 1..nextTxId : ExecuteHighRiskTx(t)
    \/ Halt

\* ---------------------------------------------------------------------------
\* SAFETY PROPERTIES - THE CRITICAL INVARIANTS
\* ---------------------------------------------------------------------------

\* Every executed transaction was assessed
AllTxsAssessed ==
    \A t \in executedTxs : t \in DOMAIN assessedTxs

\* High-risk transactions that executed were acknowledged
HighRiskRequiresAcknowledgment ==
    \A t \in executedTxs :
        t \in DOMAIN assessedTxs /\ assessedTxs[t] = HIGH => t \in acknowledged

\* No silent high-risk execution
NoSilentHighRisk ==
    \A t \in executedTxs :
        (t \in DOMAIN assessedTxs /\ assessedTxs[t] = HIGH) => 
            (t \in warningShown /\ t \in acknowledged)

\* ---------------------------------------------------------------------------
\* SPECIFICATION
\* ---------------------------------------------------------------------------

Spec == Init /\ [][Next]_vars

============================================================================
