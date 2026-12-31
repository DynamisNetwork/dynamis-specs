---------------------- MODULE HummingbirdDurableAdmission ----------------------
\* Bounded transition model for the PostgreSQL-backed Hummingbird control plane.
\*
\* Cryptographic authentication is represented by AuthorizedTxs. Receipt hashes
\* are represented by ordered links. The model checks state transitions and does
\* not claim to prove ML-DSA, BLAKE3, PostgreSQL, or Java implementations.

EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
    Nodes,
    Senders,
    TxIds,
    Payloads,
    AuthorizedTxs,
    NoNode,
    MaxNonce,
    MaxPending,
    MaxToken,
    LeaseDuration,
    MaxBootEpoch,
    EnableStaleFenceMutant

ASSUME /\ Nodes # {}
       /\ Senders # {}
       /\ TxIds # {}
       /\ Payloads # {}
       /\ AuthorizedTxs # {}
       /\ AuthorizedTxs \subseteq TxIds
       /\ (TxIds \ AuthorizedTxs) # {}
       /\ NoNode \notin Nodes
       /\ Nodes \cap Senders = {}
       /\ Nodes \cap TxIds = {}
       /\ Nodes \cap Payloads = {}
       /\ Senders \cap TxIds = {}
       /\ Senders \cap Payloads = {}
       /\ TxIds \cap Payloads = {}
       /\ MaxNonce >= 1
       /\ MaxPending >= 1
       /\ MaxToken >= 2
       /\ LeaseDuration >= 1
       /\ MaxBootEpoch >= 1
       /\ EnableStaleFenceMutant \in BOOLEAN

DecisionOutcomes == {
    "none", "control", "admitted", "duplicate", "payload_conflict",
    "nonce_replay", "nonce_gap", "inbox_full", "unauthorized",
    "stale_fence", "fencing_token_overflow"
}

RejectOutcomes == {
    "duplicate", "payload_conflict", "nonce_replay", "nonce_gap",
    "inbox_full", "unauthorized", "stale_fence",
    "fencing_token_overflow"
}

EntryType == [
    sequence : 1..MaxPending,
    transactionId : TxIds,
    sender : Senders,
    payload : Payloads,
    nonce : 1..MaxNonce,
    fencingToken : 1..MaxToken
]

ReceiptType == [
    sequence : 1..MaxPending,
    transactionId : TxIds,
    previous : 0..MaxPending,
    fencingToken : 1..MaxToken
]

EligibilityReceiptType == [
    sequence : 1..MaxPending,
    transactionId : TxIds,
    sender : Senders,
    nonce : 1..MaxNonce,
    previous : 0..MaxPending,
    fencingToken : 1..MaxToken
]

DecisionType == [
    outcome : DecisionOutcomes,
    durableBefore : 0..MaxPending,
    durableAfter : 0..MaxPending,
    writerToken : 0..MaxToken,
    canonicalToken : 0..MaxToken,
    canonicalActive : BOOLEAN
]

VARIABLES
    dbHolder,
    dbHolderBoot,
    dbToken,
    dbLeaseTtl,
    tokenHistory,
    nodeUp,
    bootEpoch,
    localBelievesLeader,
    localBoot,
    localToken,
    inboxInitialized,
    eligibilityInitialized,
    entries,
    admissionReceipts,
    eligibilityReceipts,
    senderLastNonce,
    inboxRevision,
    eligibilityRevision,
    lastAdmissionSequence,
    pendingCount,
    durableVersion,
    lastDecision

leaseVars == <<
    dbHolder, dbHolderBoot, dbToken, dbLeaseTtl, tokenHistory
>>

localVars == <<
    nodeUp, bootEpoch, localBelievesLeader, localBoot, localToken
>>

durableVars == <<
    inboxInitialized, eligibilityInitialized, entries,
    admissionReceipts, eligibilityReceipts, senderLastNonce,
    inboxRevision, eligibilityRevision, lastAdmissionSequence,
    pendingCount, durableVersion
>>

vars == <<leaseVars, localVars, durableVars, lastDecision>>

Decision(outcome, before, after, writerToken, canonicalToken,
         canonicalActive) ==
    [outcome |-> outcome,
     durableBefore |-> before,
     durableAfter |-> after,
     writerToken |-> writerToken,
     canonicalToken |-> canonicalToken,
     canonicalActive |-> canonicalActive]

TxIndices == 1..Len(entries)

ModelValues == Nodes \union Senders \union TxIds \union Payloads

Symmetry ==
    { [value \in ModelValues |->
          CASE value \in Nodes -> nodePermutation[value]
            [] value \in Senders -> senderPermutation[value]
            [] value \in AuthorizedTxs -> authorizedPermutation[value]
            [] value \in (TxIds \ AuthorizedTxs) ->
                   unauthorizedPermutation[value]
            [] OTHER -> payloadPermutation[value]]
      : nodePermutation \in Permutations(Nodes),
        senderPermutation \in Permutations(Senders),
        authorizedPermutation \in Permutations(AuthorizedTxs),
        unauthorizedPermutation \in Permutations(TxIds \ AuthorizedTxs),
        payloadPermutation \in Permutations(Payloads) }

TxIdsInInbox == {entries[i].transactionId : i \in TxIndices}

EntryIndicesFor(tx) ==
    {i \in TxIndices : entries[i].transactionId = tx}

ExactDuplicate(tx, payload) ==
    \E i \in EntryIndicesFor(tx) : entries[i].payload = payload

PayloadConflict(tx, payload) ==
    \E i \in EntryIndicesFor(tx) : entries[i].payload # payload

SenderEntryIndices(sender) ==
    {i \in TxIndices : entries[i].sender = sender}

SenderEntryNonces(sender) ==
    {entries[i].nonce : i \in SenderEntryIndices(sender)}

LocalWriter(node) ==
    /\ nodeUp[node]
    /\ localBelievesLeader[node]
    /\ localBoot[node] = bootEpoch[node]
    /\ localToken[node] > 0

CanonicalWriter(node) ==
    /\ LocalWriter(node)
    /\ dbLeaseTtl > 0
    /\ dbHolder = node
    /\ dbHolderBoot = bootEpoch[node]
    /\ localToken[node] = dbToken

StaleLocalWriter(node) ==
    LocalWriter(node) /\ ~CanonicalWriter(node)

WriterPermitted(node) ==
    CanonicalWriter(node)
    \/ (EnableStaleFenceMutant /\ StaleLocalWriter(node))

Init ==
    /\ dbHolder = NoNode
    /\ dbHolderBoot = 0
    /\ dbToken = 0
    /\ dbLeaseTtl = 0
    /\ tokenHistory = << >>
    /\ nodeUp = [node \in Nodes |-> TRUE]
    /\ bootEpoch = [node \in Nodes |-> 0]
    /\ localBelievesLeader = [node \in Nodes |-> FALSE]
    /\ localBoot = [node \in Nodes |-> 0]
    /\ localToken = [node \in Nodes |-> 0]
    /\ inboxInitialized = FALSE
    /\ eligibilityInitialized = FALSE
    /\ entries = << >>
    /\ admissionReceipts = << >>
    /\ eligibilityReceipts = << >>
    /\ senderLastNonce = [sender \in Senders |-> 0]
    /\ inboxRevision = 0
    /\ eligibilityRevision = 0
    /\ lastAdmissionSequence = 0
    /\ pendingCount = 0
    /\ durableVersion = 0
    /\ lastDecision = Decision("none", 0, 0, 0, 0, FALSE)

Acquire(node) ==
    LET sameInstance ==
            dbHolder = node /\ dbHolderBoot = bootEpoch[node] /\ dbToken > 0
        nextToken == IF sameInstance THEN dbToken ELSE dbToken + 1
    IN /\ nodeUp[node]
       /\ dbLeaseTtl = 0
       /\ sameInstance \/ dbToken < MaxToken
       /\ dbHolder' = node
       /\ dbHolderBoot' = bootEpoch[node]
       /\ dbToken' = nextToken
       /\ dbLeaseTtl' = LeaseDuration
       /\ tokenHistory' =
              IF nextToken = dbToken
              THEN tokenHistory
              ELSE Append(tokenHistory, nextToken)
       /\ localBelievesLeader' =
              [localBelievesLeader EXCEPT ![node] = TRUE]
       /\ localBoot' = [localBoot EXCEPT ![node] = bootEpoch[node]]
       /\ localToken' = [localToken EXCEPT ![node] = nextToken]
       /\ UNCHANGED <<nodeUp, bootEpoch, durableVars>>
       /\ UNCHANGED lastDecision

Renew(node) ==
    /\ CanonicalWriter(node)
    /\ dbLeaseTtl' = LeaseDuration
    /\ localBelievesLeader' =
           [localBelievesLeader EXCEPT ![node] = TRUE]
    /\ localBoot' = [localBoot EXCEPT ![node] = bootEpoch[node]]
    /\ localToken' = [localToken EXCEPT ![node] = dbToken]
    /\ UNCHANGED <<dbHolder, dbHolderBoot, dbToken, tokenHistory,
                    nodeUp, bootEpoch, durableVars>>
    /\ UNCHANGED lastDecision

ObserveLease(node) ==
    LET owns ==
            dbLeaseTtl > 0 /\ dbHolder = node
            /\ dbHolderBoot = bootEpoch[node]
    IN /\ nodeUp[node]
       /\ localBelievesLeader' =
              [localBelievesLeader EXCEPT ![node] = owns]
       /\ localBoot' = [localBoot EXCEPT ![node] = bootEpoch[node]]
       /\ localToken' = [localToken EXCEPT ![node] = dbToken]
       /\ UNCHANGED <<leaseVars, nodeUp, bootEpoch, durableVars>>
       /\ UNCHANGED lastDecision

Release(node) ==
    /\ CanonicalWriter(node)
    /\ dbLeaseTtl' = 0
    /\ localBelievesLeader' =
           [localBelievesLeader EXCEPT ![node] = FALSE]
    /\ UNCHANGED <<dbHolder, dbHolderBoot, dbToken, tokenHistory,
                    nodeUp, bootEpoch, localBoot, localToken, durableVars>>
    /\ UNCHANGED lastDecision

TickLease ==
    /\ dbLeaseTtl > 0
    /\ dbLeaseTtl' = dbLeaseTtl - 1
    /\ UNCHANGED <<dbHolder, dbHolderBoot, dbToken, tokenHistory,
                    localVars, durableVars>>
    /\ UNCHANGED lastDecision

Pause(node) ==
    /\ nodeUp[node]
    /\ nodeUp' = [nodeUp EXCEPT ![node] = FALSE]
    /\ UNCHANGED <<leaseVars, bootEpoch, localBelievesLeader,
                    localBoot, localToken, durableVars>>
    /\ UNCHANGED lastDecision

Resume(node) ==
    /\ ~nodeUp[node]
    /\ nodeUp' = [nodeUp EXCEPT ![node] = TRUE]
    /\ UNCHANGED <<leaseVars, bootEpoch, localBelievesLeader,
                    localBoot, localToken, durableVars>>
    /\ UNCHANGED lastDecision

Reboot(node) ==
    /\ bootEpoch[node] < MaxBootEpoch
    /\ nodeUp' = [nodeUp EXCEPT ![node] = TRUE]
    /\ bootEpoch' = [bootEpoch EXCEPT ![node] = @ + 1]
    /\ localBelievesLeader' =
           [localBelievesLeader EXCEPT ![node] = FALSE]
    /\ localBoot' = [localBoot EXCEPT ![node] = bootEpoch[node] + 1]
    /\ localToken' = [localToken EXCEPT ![node] = 0]
    /\ UNCHANGED <<leaseVars, durableVars>>
    /\ UNCHANGED lastDecision

InitializeInbox(node) ==
    /\ CanonicalWriter(node)
    /\ ~inboxInitialized
    /\ inboxInitialized' = TRUE
    /\ inboxRevision' = 1
    /\ UNCHANGED <<leaseVars, localVars, eligibilityInitialized,
                    entries, admissionReceipts, eligibilityReceipts,
                    senderLastNonce, eligibilityRevision,
                    lastAdmissionSequence, pendingCount, durableVersion>>
    /\ UNCHANGED lastDecision

InitializeEligibility(node) ==
    /\ CanonicalWriter(node)
    /\ inboxInitialized
    /\ ~eligibilityInitialized
    /\ eligibilityInitialized' = TRUE
    /\ eligibilityRevision' = 1
    /\ UNCHANGED <<leaseVars, localVars, inboxInitialized,
                    entries, admissionReceipts, eligibilityReceipts,
                    senderLastNonce, inboxRevision,
                    lastAdmissionSequence, pendingCount, durableVersion>>
    /\ UNCHANGED lastDecision

AdmitNew(node, sender, tx, payload, nonce) ==
    LET nextSequence == lastAdmissionSequence + 1
        writerToken == localToken[node]
        entry == [sequence |-> nextSequence,
                  transactionId |-> tx,
                  sender |-> sender,
                  payload |-> payload,
                  nonce |-> nonce,
                  fencingToken |-> writerToken]
        admissionReceipt ==
            [sequence |-> nextSequence,
             transactionId |-> tx,
             previous |-> Len(admissionReceipts),
             fencingToken |-> writerToken]
        eligibilityReceipt ==
            [sequence |-> nextSequence,
             transactionId |-> tx,
             sender |-> sender,
             nonce |-> nonce,
             previous |-> Len(eligibilityReceipts),
             fencingToken |-> writerToken]
    IN /\ WriterPermitted(node)
       /\ inboxInitialized
       /\ eligibilityInitialized
       /\ tx \in AuthorizedTxs
       /\ tx \notin TxIdsInInbox
       /\ pendingCount < MaxPending
       /\ nonce = senderLastNonce[sender] + 1
       /\ nonce <= MaxNonce
       /\ entries' = Append(entries, entry)
       /\ admissionReceipts' = Append(admissionReceipts, admissionReceipt)
       /\ eligibilityReceipts' =
              Append(eligibilityReceipts, eligibilityReceipt)
       /\ senderLastNonce' =
              [senderLastNonce EXCEPT ![sender] = nonce]
       /\ inboxRevision' = inboxRevision + 1
       /\ eligibilityRevision' = eligibilityRevision + 1
       /\ lastAdmissionSequence' = nextSequence
       /\ pendingCount' = pendingCount + 1
       /\ durableVersion' = durableVersion + 1
       /\ UNCHANGED <<leaseVars, localVars,
                       inboxInitialized, eligibilityInitialized>>
       /\ lastDecision' =
              Decision("admitted", durableVersion, durableVersion + 1,
                       writerToken, dbToken, CanonicalWriter(node))

RejectExactDuplicate(node, tx, payload) ==
    /\ LocalWriter(node)
    /\ ExactDuplicate(tx, payload)
    /\ UNCHANGED <<leaseVars, localVars, durableVars>>
    /\ lastDecision' =
           Decision("duplicate", durableVersion, durableVersion,
                    localToken[node], dbToken, CanonicalWriter(node))

RejectPayloadConflict(node, tx, payload) ==
    /\ LocalWriter(node)
    /\ PayloadConflict(tx, payload)
    /\ UNCHANGED <<leaseVars, localVars, durableVars>>
    /\ lastDecision' =
           Decision("payload_conflict", durableVersion, durableVersion,
                    localToken[node], dbToken, CanonicalWriter(node))

RejectUnauthorized(node, tx) ==
    /\ LocalWriter(node)
    /\ tx \notin AuthorizedTxs
    /\ tx \notin TxIdsInInbox
    /\ UNCHANGED <<leaseVars, localVars, durableVars>>
    /\ lastDecision' =
           Decision("unauthorized", durableVersion, durableVersion,
                    localToken[node], dbToken, CanonicalWriter(node))

RejectNonceReplay(node, sender, tx, nonce) ==
    /\ LocalWriter(node)
    /\ tx \notin TxIdsInInbox
    /\ nonce \in 0..MaxNonce
    /\ nonce < senderLastNonce[sender] + 1
    /\ UNCHANGED <<leaseVars, localVars, durableVars>>
    /\ lastDecision' =
           Decision("nonce_replay", durableVersion, durableVersion,
                    localToken[node], dbToken, CanonicalWriter(node))

RejectNonceGap(node, sender, tx, nonce) ==
    /\ LocalWriter(node)
    /\ tx \notin TxIdsInInbox
    /\ nonce \in 0..MaxNonce
    /\ nonce > senderLastNonce[sender] + 1
    /\ UNCHANGED <<leaseVars, localVars, durableVars>>
    /\ lastDecision' =
           Decision("nonce_gap", durableVersion, durableVersion,
                    localToken[node], dbToken, CanonicalWriter(node))

RejectInboxFull(node, tx) ==
    /\ LocalWriter(node)
    /\ tx \notin TxIdsInInbox
    /\ pendingCount = MaxPending
    /\ UNCHANGED <<leaseVars, localVars, durableVars>>
    /\ lastDecision' =
           Decision("inbox_full", durableVersion, durableVersion,
                    localToken[node], dbToken, CanonicalWriter(node))

RejectStaleFence(node) ==
    /\ StaleLocalWriter(node)
    /\ UNCHANGED <<leaseVars, localVars, durableVars>>
    /\ lastDecision' =
           Decision("stale_fence", durableVersion, durableVersion,
                    localToken[node], dbToken, CanonicalWriter(node))

RejectTokenOverflow(node) ==
    /\ nodeUp[node]
    /\ dbLeaseTtl = 0
    /\ dbToken = MaxToken
    /\ ~(dbHolder = node /\ dbHolderBoot = bootEpoch[node])
    /\ UNCHANGED <<leaseVars, localVars, durableVars>>
    /\ lastDecision' =
           Decision("fencing_token_overflow", durableVersion,
                    durableVersion, localToken[node], dbToken,
                    CanonicalWriter(node))

AcquireAny == \E node \in Nodes : Acquire(node)
RenewAny == \E node \in Nodes : Renew(node)
ObserveAny == \E node \in Nodes : ObserveLease(node)
ReleaseAny == \E node \in Nodes : Release(node)
PauseAny == \E node \in Nodes : Pause(node)
ResumeAny == \E node \in Nodes : Resume(node)
RebootAny == \E node \in Nodes : Reboot(node)
InitializeInboxAny == \E node \in Nodes : InitializeInbox(node)
InitializeEligibilityAny ==
    \E node \in Nodes : InitializeEligibility(node)
AdmitAny ==
    \E node \in Nodes, sender \in Senders, tx \in TxIds,
       payload \in Payloads, nonce \in 1..MaxNonce :
        AdmitNew(node, sender, tx, payload, nonce)
RejectDuplicateAny ==
    \E node \in Nodes, tx \in TxIds, payload \in Payloads :
        RejectExactDuplicate(node, tx, payload)
RejectConflictAny ==
    \E node \in Nodes, tx \in TxIds, payload \in Payloads :
        RejectPayloadConflict(node, tx, payload)
RejectUnauthorizedAny ==
    \E node \in Nodes, tx \in TxIds : RejectUnauthorized(node, tx)
RejectReplayAny ==
    \E node \in Nodes, sender \in Senders, tx \in TxIds,
       nonce \in 0..MaxNonce :
        RejectNonceReplay(node, sender, tx, nonce)
RejectGapAny ==
    \E node \in Nodes, sender \in Senders, tx \in TxIds,
       nonce \in 0..MaxNonce :
        RejectNonceGap(node, sender, tx, nonce)
RejectFullAny ==
    \E node \in Nodes, tx \in TxIds : RejectInboxFull(node, tx)
RejectStaleAny == \E node \in Nodes : RejectStaleFence(node)
RejectOverflowAny == \E node \in Nodes : RejectTokenOverflow(node)

Next ==
    \/ AcquireAny
    \/ RenewAny
    \/ ObserveAny
    \/ ReleaseAny
    \/ TickLease
    \/ PauseAny
    \/ ResumeAny
    \/ RebootAny
    \/ InitializeInboxAny
    \/ InitializeEligibilityAny
    \/ AdmitAny
    \/ RejectDuplicateAny
    \/ RejectConflictAny
    \/ RejectUnauthorizedAny
    \/ RejectReplayAny
    \/ RejectGapAny
    \/ RejectFullAny
    \/ RejectStaleAny
    \/ RejectOverflowAny

SafetySpec == Init /\ [][Next]_vars

LivenessNext ==
    \/ AcquireAny
    \/ RenewAny
    \/ ObserveAny
    \/ ReleaseAny
    \/ TickLease
    \/ PauseAny
    \/ ResumeAny
    \/ RebootAny

LivenessSpec ==
    Init
    /\ [][LivenessNext]_vars
    /\ WF_vars(AcquireAny)
    /\ WF_vars(TickLease)

Spec == SafetySpec /\ WF_vars(AcquireAny) /\ WF_vars(TickLease)

TypeOK ==
    /\ dbHolder \in Nodes \union {NoNode}
    /\ dbHolderBoot \in 0..MaxBootEpoch
    /\ dbToken \in 0..MaxToken
    /\ dbLeaseTtl \in 0..LeaseDuration
    /\ tokenHistory \in Seq(1..MaxToken)
    /\ nodeUp \in [Nodes -> BOOLEAN]
    /\ bootEpoch \in [Nodes -> 0..MaxBootEpoch]
    /\ localBelievesLeader \in [Nodes -> BOOLEAN]
    /\ localBoot \in [Nodes -> 0..MaxBootEpoch]
    /\ localToken \in [Nodes -> 0..MaxToken]
    /\ inboxInitialized \in BOOLEAN
    /\ eligibilityInitialized \in BOOLEAN
    /\ entries \in Seq(EntryType)
    /\ admissionReceipts \in Seq(ReceiptType)
    /\ eligibilityReceipts \in Seq(EligibilityReceiptType)
    /\ senderLastNonce \in [Senders -> 0..MaxNonce]
    /\ inboxRevision \in 0..(MaxPending + 1)
    /\ eligibilityRevision \in 0..(MaxPending + 1)
    /\ lastAdmissionSequence \in 0..MaxPending
    /\ pendingCount \in 0..MaxPending
    /\ durableVersion \in 0..MaxPending
    /\ lastDecision \in DecisionType

CanonicalWriters == {node \in Nodes : CanonicalWriter(node)}

SingleAuthoritativeWriter == Cardinality(CanonicalWriters) <= 1

TokenHistoryConsistent ==
    /\ Len(tokenHistory) = dbToken
    /\ \A i \in 1..Len(tokenHistory) : tokenHistory[i] = i

InitializedStateConsistent ==
    /\ eligibilityInitialized => inboxInitialized
    /\ (~inboxInitialized => inboxRevision = 0)
    /\ (inboxInitialized => inboxRevision = Len(entries) + 1)
    /\ (~eligibilityInitialized => eligibilityRevision = 0)
    /\ (eligibilityInitialized => eligibilityRevision = Len(entries) + 1)
    /\ (Len(entries) > 0 => inboxInitialized /\ eligibilityInitialized)

AdmissionSequencesContiguous ==
    /\ lastAdmissionSequence = Len(entries)
    /\ pendingCount = Len(entries)
    /\ durableVersion = Len(entries)
    /\ \A i \in TxIndices : entries[i].sequence = i

NoDuplicateTransactionIds ==
    \A i, j \in TxIndices :
        i # j => entries[i].transactionId # entries[j].transactionId

AtomicAdmissionEligibility ==
    /\ Len(admissionReceipts) = Len(entries)
    /\ Len(eligibilityReceipts) = Len(entries)
    /\ \A i \in TxIndices :
        /\ admissionReceipts[i].sequence = i
        /\ eligibilityReceipts[i].sequence = i
        /\ admissionReceipts[i].transactionId = entries[i].transactionId
        /\ eligibilityReceipts[i].transactionId = entries[i].transactionId
        /\ eligibilityReceipts[i].sender = entries[i].sender
        /\ eligibilityReceipts[i].nonce = entries[i].nonce

SenderNonceContiguous ==
    \A sender \in Senders :
        /\ senderLastNonce[sender] = Cardinality(SenderEntryIndices(sender))
        /\ SenderEntryNonces(sender) = 1..senderLastNonce[sender]

ReceiptChainsConsistent ==
    \A i \in TxIndices :
        /\ admissionReceipts[i].previous = i - 1
        /\ eligibilityReceipts[i].previous = i - 1

ReceiptFencingMonotonic ==
    \A i \in 2..Len(entries) :
        /\ admissionReceipts[i - 1].fencingToken
           <= admissionReceipts[i].fencingToken
        /\ eligibilityReceipts[i - 1].fencingToken
           <= eligibilityReceipts[i].fencingToken

AllAdmittedAuthorized ==
    \A i \in TxIndices : entries[i].transactionId \in AuthorizedTxs

RejectedDecisionsDoNotMutate ==
    lastDecision.outcome \in RejectOutcomes =>
        lastDecision.durableBefore = lastDecision.durableAfter

DecisionRevisionAccounting ==
    IF lastDecision.outcome = "admitted"
    THEN /\ lastDecision.durableAfter = lastDecision.durableBefore + 1
         /\ durableVersion = lastDecision.durableAfter
    ELSE lastDecision.durableAfter = lastDecision.durableBefore

OnlyCurrentFenceMayMutate ==
    lastDecision.outcome = "admitted" =>
        /\ lastDecision.canonicalActive
        /\ lastDecision.writerToken = lastDecision.canonicalToken

LeaseExpiredWithSurvivor ==
    dbLeaseTtl = 0 /\ dbToken < MaxToken /\ \E node \in Nodes : nodeUp[node]

LeaseActive == dbLeaseTtl > 0

SurvivorAlwaysAvailable == []\E node \in Nodes : nodeUp[node]

EventualTakeoverAfterExpiry ==
    SurvivorAlwaysAvailable => (LeaseExpiredWithSurvivor ~> LeaseActive)

=============================================================================
