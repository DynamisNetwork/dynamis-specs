------------------------ MODULE ConfidentialInscription ------------------------
EXTENDS Integers, Sequences, TLC, FiniteSets

\* CONSTANTS
CONSTANTS
    Creators,
    Content,
    Keys,
    MaxPoH

\* VARIABLES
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
    pohTarget: Nat,
    status: {"ENCRYPTED", "REVEALED"}
]

TypeOK ==
    /\ currentPoH \in 0..MaxPoH
    /\ publicKeys \subseteq Keys
    /\ nextId \in Nat
    /\ \A id \in DOMAIN inscriptions : inscriptions[id] \in InscriptionRecord

\* INITIAL STATE
Init ==
    /\ inscriptions = <<>>
    /\ currentPoH = 0
    /\ publicKeys = {}
    /\ readableContent = {}
    /\ nextId = 1

\* ACTIONS(1) Create
CreateInscription(creator, content, key, timeLockDelay) ==
    /\ creator \in Creators
    /\ content \in Content
    /\ key \in Keys
    /\ timeLockDelay \in 0..1
    /\ Len(inscriptions) < 2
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

\* ACTIONS(2) Tick
Tick ==
    /\ currentPoH < MaxPoH
    /\ currentPoH' = currentPoH + 1
    /\ UNCHANGED <<inscriptions, publicKeys, readableContent, nextId>>

\* ACTIONS(3) Reveal
RevealKey(id, key) ==
    /\ id \in 1..Len(inscriptions)
    /\ inscriptions[id].status = "ENCRYPTED"
    /\ key = inscriptions[id].encryptionKey
    /\ currentPoH >= inscriptions[id].pohTarget
    /\ inscriptions' = [inscriptions EXCEPT ![id].status = "REVEALED"]
    /\ publicKeys' = publicKeys \union {key}
    /\ readableContent' = readableContent \union {[id |-> id, content |-> inscriptions[id].encryptedContent]}
    /\ UNCHANGED <<currentPoH, nextId>>

\* ACTIONS(4) Terminating
Terminating ==
    /\ currentPoH = MaxPoH
    /\ UNCHANGED vars

\* NEXT STATE
Next ==
    \/ \E c \in Creators, m \in Content, k \in Keys, t \in 0..1 : CreateInscription(c, m, k, t)
    \/ Tick
    \/ \E id \in 1..Len(inscriptions), k \in Keys : RevealKey(id, k)
    \/ Terminating

\* SAFETY PROPERTIES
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
        inscriptions[item.id].integrityHash = item.content

\* SPECIFICATION
Spec == Init /\ [][Next]_vars

=============================================================================
