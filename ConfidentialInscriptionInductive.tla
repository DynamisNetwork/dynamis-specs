------------------- MODULE ConfidentialInscriptionInductive -------------------
EXTENDS Integers, Sequences, TLC, FiniteSets

\* CONSTANTS - Same as base spec
CONSTANTS
    Creators,
    Content,
    Keys,
    MaxPoH

\* VARIABLES - Same as base spec
VARIABLES
    inscriptions,
    currentPoH,
    publicKeys,
    readableContent,
    nextId

vars == <<inscriptions, currentPoH, publicKeys, readableContent, nextId>>

\* TYPE DEFINITIONS
InscriptionRecord == [
    creator: Creators,
    encryptedContent: Content,
    encryptionKey: Keys,
    integrityHash: Content,
    pohTarget: 0..5,
    status: {"ENCRYPTED", "REVEALED"}
]

TypeOK ==
    /\ currentPoH \in 0..MaxPoH
    /\ publicKeys \in SUBSET Keys
    /\ nextId \in 0..5
    \* Explicitly generate bounded sequences [1..0 -> Record] \cup [1..1 -> Record] \cup [1..2 -> Record]
    /\ inscriptions \in UNION {[1..n -> InscriptionRecord] : n \in 0..2}
    \* Must define readableContent domain for state generation
    /\ readableContent \in SUBSET [id: 1..2, content: Content]

\* SAFETY PROPERTIES (INVARIANTS TO PROVE)

ConfidentialityProperty ==
    \A item \in readableContent :
        \E id \in 1..Len(inscriptions) :
            /\ inscriptions[id].encryptedContent = item.content
            /\ inscriptions[id].encryptionKey \in publicKeys

TimeLockRespected ==
    \A id \in 1..Len(inscriptions) :
        (inscriptions[id].status = "REVEALED") => (currentPoH >= inscriptions[id].pohTarget)

IntegrityProperty ==
    \A item \in readableContent :
        /\ item.id \in DOMAIN inscriptions
        /\ inscriptions[item.id].integrityHash = item.content

\* INDUCTIVE INVARIANT
\* The conjunction of TypeOK and all safety properties.
\* If (InductiveInvariant /\ Next) => InductiveInvariant', then safety holds forever.
InductiveInvariant ==
    /\ TypeOK
    /\ ConfidentialityProperty
    /\ TimeLockRespected
    /\ IntegrityProperty

\* ACTIONS (Copied from Base Spec)
CreateInscription(creator, content, key, timeLockDelay) ==
    /\ creator \in Creators
    /\ content \in Content
    /\ key \in Keys
    /\ timeLockDelay \in 0..2
    /\ Len(inscriptions) < 2  \* Bound is critical for inductive proof
    /\ nextId < 5             \* GUARD: Prevent overflowing finite ID space
    /\ inscriptions' = Append(inscriptions, [
            creator |-> creator,
            encryptedContent |-> content, 
            encryptionKey |-> key,
            integrityHash |-> content,
            pohTarget |-> currentPoH + timeLockDelay,
            status |-> "ENCRYPTED"
       ])
    /\ nextId' = nextId + 1
    /\ UNCHANGED <<currentPoH, publicKeys, readableContent>>

Tick ==
    /\ currentPoH < MaxPoH  \* GUARD: Inductive step must respect bounds
    /\ currentPoH' = currentPoH + 1
    /\ UNCHANGED <<inscriptions, publicKeys, readableContent, nextId>>

RevealKey(id, key) ==
    /\ id \in 1..Len(inscriptions)
    /\ inscriptions[id].status = "ENCRYPTED"
    /\ key = inscriptions[id].encryptionKey
    /\ currentPoH >= inscriptions[id].pohTarget
    /\ inscriptions' = [inscriptions EXCEPT ![id].status = "REVEALED"]
    /\ publicKeys' = publicKeys \union {key}
    /\ readableContent' = readableContent \union {[id |-> id, content |-> inscriptions[id].encryptedContent]}
    /\ UNCHANGED <<currentPoH, nextId>>

\* Terminating action for bounded model checking
Terminating ==
    /\ currentPoH = MaxPoH
    /\ UNCHANGED vars

\* NEXT STATE relation
Next ==
    \/ \E c \in Creators, m \in Content, k \in Keys, t \in {0,1} : CreateInscription(c, m, k, t)
    \/ Tick
    \/ \E id \in 1..Len(inscriptions), k \in Keys : RevealKey(id, k)
    \/ Terminating

\* SPECIFICATION for Inductive Check
\* Instead of starting from Init, we start from ANY state that satisfies the InductiveInvariant
Spec == InductiveInvariant /\ [][Next]_vars

=============================================================================
