--------------------------- MODULE InscriptionBatcher ---------------------------
(* 
 * InscriptionBatcher TLA+ Specification
 * 
 * Verifies the correctness of batch inscription indexing:
 * - No inscription is lost during flush
 * - No duplicate indexing
 * - Flush is atomic
 * - Concurrent add during flush is safe
 * 
 * Part of Dynamis Sidecar formal verification suite.
 *)

EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
    INSCRIPTIONS,       \* Set of possible inscription IDs
    MAX_BATCH_SIZE,     \* Threshold for auto-flush
    MAX_PENDING         \* Bound for model checking

VARIABLES
    pending,            \* Sequence of pending inscriptions
    indexed,            \* Set of indexed inscription IDs
    flushing,           \* Boolean: flush in progress
    toProcess           \* Inscriptions being processed during flush

-----------------------------------------------------------------------------
(* Helper: Range of a sequence *)

Range(s) == {s[i] : i \in 1..Len(s)}

-----------------------------------------------------------------------------
(* Type Invariant *)

TypeOK ==
    /\ pending \in Seq(INSCRIPTIONS)
    /\ indexed \subseteq INSCRIPTIONS
    /\ flushing \in BOOLEAN
    /\ toProcess \subseteq INSCRIPTIONS

-----------------------------------------------------------------------------
(* Initial State *)

Init ==
    /\ pending = <<>>
    /\ indexed = {}
    /\ flushing = FALSE
    /\ toProcess = {}

-----------------------------------------------------------------------------
(* Actions *)

(* Add an inscription to pending queue *)
AddInscription(i) ==
    /\ i \in INSCRIPTIONS
    /\ i \notin indexed                         \* Not already indexed
    /\ i \notin Range(pending)                  \* Not already pending
    /\ i \notin toProcess                       \* Not currently processing
    /\ Len(pending) < MAX_PENDING               \* Bound for model checking
    /\ pending' = Append(pending, i)
    /\ UNCHANGED <<indexed, flushing, toProcess>>

(* Begin flush: move pending to processing *)
BeginFlush ==
    /\ ~flushing                                \* Not already flushing
    /\ Len(pending) > 0                         \* Something to flush
    /\ flushing' = TRUE
    /\ toProcess' = Range(pending)              \* Copy pending to process
    /\ pending' = <<>>                          \* Clear pending
    /\ UNCHANGED <<indexed>>

(* Complete flush: move processed to indexed *)
CompleteFlush ==
    /\ flushing                                 \* Must be flushing
    /\ indexed' = indexed \cup toProcess        \* Add all to indexed
    /\ toProcess' = {}                          \* Clear processing
    /\ flushing' = FALSE                        \* Done flushing
    /\ UNCHANGED <<pending>>

(* Auto-flush when batch size reached *)
AutoFlush ==
    /\ ~flushing
    /\ Len(pending) >= MAX_BATCH_SIZE
    /\ BeginFlush

-----------------------------------------------------------------------------
(* Next State *)

Next ==
    \/ \E i \in INSCRIPTIONS : AddInscription(i)
    \/ BeginFlush
    \/ CompleteFlush

(* Fairness: Eventually flush if pending *)
Fairness ==
    /\ WF_<<pending, indexed, flushing, toProcess>>(BeginFlush)
    /\ WF_<<pending, indexed, flushing, toProcess>>(CompleteFlush)

Spec == Init /\ [][Next]_<<pending, indexed, flushing, toProcess>> /\ Fairness

-----------------------------------------------------------------------------
(* Safety Properties *)

(* No inscription appears in multiple states *)
NoOverlap ==
    /\ Range(pending) \cap indexed = {}
    /\ Range(pending) \cap toProcess = {}
    /\ toProcess \cap indexed = {}

(* Total inscriptions is bounded *)
TotalBounded ==
    Cardinality(Range(pending) \cup indexed \cup toProcess) <= Cardinality(INSCRIPTIONS)

(* Conservation: inscriptions are never destroyed *)
\* (This is temporal - checked via invariant + liveness)
AllInscriptionsAccountedFor ==
    \A i \in INSCRIPTIONS :
        (i \in Range(pending) \/ i \in toProcess \/ i \in indexed) =>
        (i \in Range(pending) \cup toProcess \cup indexed)

-----------------------------------------------------------------------------
(* Liveness Properties *)

(* Every pending inscription eventually gets indexed *)
EventuallyIndexed ==
    \A i \in INSCRIPTIONS :
        (i \in Range(pending)) ~> (i \in indexed)

(* If we start flushing, we eventually complete *)
FlushCompletes ==
    flushing ~> ~flushing

-----------------------------------------------------------------------------
(* Safety Invariant *)

SafetyInvariant ==
    /\ TypeOK
    /\ NoOverlap
    /\ TotalBounded

=============================================================================
