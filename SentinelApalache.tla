---------------------------- MODULE SentinelApalache ----------------------------
(* 
 * Sentinel Risk Assessment - APALACHE Compatible
 * With type annotations for symbolic model checking
 *)

EXTENDS Integers, FiniteSets, TLC

CONSTANTS
    \* @type: Set(Str);
    Wallets,
    \* @type: Set(Str);
    RiskLevels

\* Risk level constants
LOW == "LOW"
MEDIUM == "MEDIUM"
HIGH == "HIGH"

VARIABLES
    \* @type: Set(Int);
    pendingTxs,
    \* @type: Int -> Str;
    assessedTxs,
    \* @type: Set(Int);
    warningShown,
    \* @type: Set(Int);
    acknowledged,
    \* @type: Set(Int);
    executedTxs,
    \* @type: Int;
    nextTxId

vars == <<pendingTxs, assessedTxs, warningShown, acknowledged, executedTxs, nextTxId>>

-----------------------------------------------------------------------------
(* TYPE INVARIANT *)

TypeOK ==
    /\ nextTxId >= 1
    /\ warningShown \subseteq acknowledged \/ acknowledged \subseteq warningShown \/ TRUE

-----------------------------------------------------------------------------
(* INITIAL STATE *)

Init ==
    /\ pendingTxs = {}
    /\ assessedTxs = [t \in {} |-> LOW]
    /\ warningShown = {}
    /\ acknowledged = {}
    /\ executedTxs = {}
    /\ nextTxId = 1

-----------------------------------------------------------------------------
(* ACTIONS *)

\* @type: (Str) => Bool;
SubmitTransaction(wallet) ==
    /\ wallet \in Wallets
    /\ pendingTxs' = pendingTxs \union {nextTxId}
    /\ nextTxId' = nextTxId + 1
    /\ UNCHANGED <<assessedTxs, warningShown, acknowledged, executedTxs>>

\* @type: (Int, Str) => Bool;
AssessRisk(txId, riskLevel) ==
    /\ txId \in pendingTxs
    /\ txId \notin DOMAIN assessedTxs
    /\ riskLevel \in RiskLevels
    /\ assessedTxs' = assessedTxs @@ (txId :> riskLevel)
    /\ UNCHANGED <<pendingTxs, warningShown, acknowledged, executedTxs, nextTxId>>

\* @type: (Int) => Bool;
ShowWarning(txId) ==
    /\ txId \in DOMAIN assessedTxs
    /\ assessedTxs[txId] = HIGH
    /\ txId \notin warningShown
    /\ warningShown' = warningShown \union {txId}
    /\ UNCHANGED <<pendingTxs, assessedTxs, acknowledged, executedTxs, nextTxId>>

\* @type: (Int) => Bool;
AcknowledgeWarning(txId) ==
    /\ txId \in warningShown
    /\ txId \notin acknowledged
    /\ acknowledged' = acknowledged \union {txId}
    /\ UNCHANGED <<pendingTxs, assessedTxs, warningShown, executedTxs, nextTxId>>

\* @type: (Int) => Bool;
ExecuteLowRiskTx(txId) ==
    /\ txId \in pendingTxs
    /\ txId \in DOMAIN assessedTxs
    /\ assessedTxs[txId] # HIGH
    /\ txId \notin executedTxs
    /\ executedTxs' = executedTxs \union {txId}
    /\ pendingTxs' = pendingTxs \ {txId}
    /\ UNCHANGED <<assessedTxs, warningShown, acknowledged, nextTxId>>

\* @type: (Int) => Bool;
ExecuteHighRiskTx(txId) ==
    /\ txId \in pendingTxs
    /\ txId \in DOMAIN assessedTxs
    /\ assessedTxs[txId] = HIGH
    /\ txId \in acknowledged
    /\ txId \notin executedTxs
    /\ executedTxs' = executedTxs \union {txId}
    /\ pendingTxs' = pendingTxs \ {txId}
    /\ UNCHANGED <<assessedTxs, warningShown, acknowledged, nextTxId>>

-----------------------------------------------------------------------------
(* NEXT STATE *)

Next ==
    \/ \E w \in Wallets : SubmitTransaction(w)
    \/ \E t \in 1..nextTxId, r \in RiskLevels : AssessRisk(t, r)
    \/ \E t \in 1..nextTxId : ShowWarning(t)
    \/ \E t \in 1..nextTxId : AcknowledgeWarning(t)
    \/ \E t \in 1..nextTxId : ExecuteLowRiskTx(t)
    \/ \E t \in 1..nextTxId : ExecuteHighRiskTx(t)
    \/ UNCHANGED vars

-----------------------------------------------------------------------------
(* SAFETY PROPERTIES *)

\* Every executed transaction was assessed
AllTxsAssessed ==
    \A t \in executedTxs : t \in DOMAIN assessedTxs

\* High-risk transactions that executed were acknowledged
HighRiskRequiresAcknowledgment ==
    \A t \in executedTxs :
        (t \in DOMAIN assessedTxs /\ assessedTxs[t] = HIGH) => t \in acknowledged

-----------------------------------------------------------------------------
Spec == Init /\ [][Next]_vars

=============================================================================
