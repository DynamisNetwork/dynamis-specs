------------------------- MODULE InscriptionBatcherApalache -------------------------
(* 
 * InscriptionBatcher - APALACHE Compatible
 * With type annotations for symbolic model checking
 *)

EXTENDS Naturals, Sequences, FiniteSets, TLC

\* Hardcoded constants
INSCRIPTIONS == {"i1", "i2", "i3", "i4"}
MAX_BATCH_SIZE == 2
MAX_PENDING == 3

VARIABLES
    \* @type: Seq(Str);
    pending,
    \* @type: Set(Str);
    indexed,
    \* @type: Bool;
    flushing,
    \* @type: Set(Str);
    toProcess

vars == <<pending, indexed, flushing, toProcess>>

-----------------------------------------------------------------------------
(* HELPERS *)

\* Helper for checking if an element is in a sequence
\* @type: (Str, Seq(Str)) => Bool;
InSeq(x, s) ==
    \E idx \in 1..MAX_PENDING : idx <= Len(s) /\ s[idx] = x

\* @type: (Seq(Str)) => Set(Str);
SeqToSet(s) == 
    {s[i] : i \in {j \in 1..MAX_PENDING : j <= Len(s)}}

-----------------------------------------------------------------------------
(* TYPE INVARIANT *)

TypeOK ==
    /\ Len(pending) <= MAX_PENDING
    /\ flushing \in BOOLEAN

-----------------------------------------------------------------------------
(* INITIAL STATE *)

Init ==
    /\ pending = <<>>
    /\ indexed = {}
    /\ flushing = FALSE
    /\ toProcess = {}

-----------------------------------------------------------------------------
(* ACTIONS *)

\* @type: (Str) => Bool;
AddInscription(i) ==
    /\ i \in INSCRIPTIONS
    /\ i \notin indexed
    /\ ~InSeq(i, pending)
    /\ i \notin toProcess
    /\ Len(pending) < MAX_PENDING
    /\ pending' = Append(pending, i)
    /\ UNCHANGED <<indexed, flushing, toProcess>>

BeginFlush ==
    /\ ~flushing
    /\ Len(pending) > 0
    /\ flushing' = TRUE
    /\ toProcess' = SeqToSet(pending)
    /\ pending' = <<>>
    /\ UNCHANGED <<indexed>>

CompleteFlush ==
    /\ flushing
    /\ indexed' = indexed \cup toProcess
    /\ toProcess' = {}
    /\ flushing' = FALSE
    /\ UNCHANGED <<pending>>

-----------------------------------------------------------------------------
(* NEXT STATE *)

Next ==
    \/ \E i \in INSCRIPTIONS : AddInscription(i)
    \/ BeginFlush
    \/ CompleteFlush
    \/ UNCHANGED vars

-----------------------------------------------------------------------------
(* SAFETY PROPERTIES *)

NoOverlap ==
    /\ SeqToSet(pending) \cap indexed = {}
    /\ SeqToSet(pending) \cap toProcess = {}
    /\ toProcess \cap indexed = {}

TotalBounded ==
    Cardinality(SeqToSet(pending) \cup indexed \cup toProcess) <= Cardinality(INSCRIPTIONS)

-----------------------------------------------------------------------------
Spec == Init /\ [][Next]_vars

=============================================================================
