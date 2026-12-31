------------------- MODULE HummingbirdTransferEligibility -------------------
\* Bounded transfer-authority model for Hummingbird's V7/V8 PostgreSQL state.
\*
\* AuthenticatedV2 models a request whose ML-DSA signature, sender binding,
\* canonical JSON, and network ID have already been validated. VerifiedDeposit
\* models a Peregrine Deposit event that passed the typed bridge adapter.
\* BLAKE3 receipt identifiers are represented by ordered receipt links.
\*
\* This model checks transition design. It does not prove ML-DSA, BLAKE3,
\* PostgreSQL transaction isolation, Java, or SQL implementation correctness.

EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS
    Nodes,
    Accounts,
    TxIds,
    Payloads,
    NoNode,
    N1,
    N2,
    A1,
    A2,
    T1,
    T2,
    P1,
    P2,
    MaxBalance,
    MaxAmount,
    MaxNonce,
    MaxEntries,
    MaxToken,
    MaxBootEpoch,
    MaxProofDepth,
    EnableBalanceGuardMutant

ASSUME /\ Nodes = {N1, N2}
       /\ Accounts = {A1, A2}
       /\ TxIds = {T1, T2}
       /\ Payloads = {P1, P2}
       /\ N1 # N2
       /\ A1 # A2
       /\ T1 # T2
       /\ P1 # P2
       /\ NoNode \notin Nodes
       /\ Nodes \cap Accounts = {}
       /\ Nodes \cap TxIds = {}
       /\ Nodes \cap Payloads = {}
       /\ Accounts \cap TxIds = {}
       /\ Accounts \cap Payloads = {}
       /\ TxIds \cap Payloads = {}
       /\ MaxBalance >= 2
       /\ MaxAmount >= 1
       /\ MaxNonce >= 2
       /\ MaxEntries >= 2
       /\ MaxToken >= 2
       /\ MaxBootEpoch >= 1
       /\ MaxProofDepth >= 1
       /\ EnableBalanceGuardMutant \in BOOLEAN

Kinds == {"v1", "v2"}
Policies == {"legacy", "transfer"}
MutationOutcomes == {"deposit", "v1_admitted", "v2_reserved"}
ControlOutcomes == {"none", "control", "acquire", "release", "expire",
                    "observe", "pause", "resume", "restart"}
RejectOutcomes == {"duplicate", "payload_conflict", "v1_disabled",
                   "v2_disabled", "nonce_replay", "nonce_gap",
                   "insufficient_balance", "inbox_full", "stale_fence"}
DecisionOutcomes == MutationOutcomes \union ControlOutcomes \union RejectOutcomes
MaxCost == 2 * MaxAmount
MaxRevision == (MaxBalance * Cardinality(Accounts)) + MaxEntries

EntryType == [
    sequence : 1..MaxEntries,
    transactionId : TxIds,
    kind : Kinds,
    sender : Accounts,
    payload : Payloads,
    nonce : 0..MaxNonce,
    cost : 0..MaxCost,
    fencingToken : 1..MaxToken
]

ReservationType == [
    sequence : 1..MaxEntries,
    transactionId : TxIds,
    sender : Accounts,
    cost : 1..MaxCost,
    previous : 0..MaxEntries,
    fencingToken : 1..MaxToken
]

ReceiptType == [
    sequence : 1..MaxEntries,
    transactionId : TxIds,
    sender : Accounts,
    cost : 1..MaxCost,
    previous : 0..MaxEntries,
    previousInboxRevision : 0..MaxRevision,
    resultingInboxRevision : 0..MaxRevision,
    previousNonceRevision : 0..MaxRevision,
    resultingNonceRevision : 0..MaxRevision,
    previousAccountRevision : 0..MaxRevision,
    resultingAccountRevision : 0..MaxRevision,
    previousReservationRevision : 0..MaxRevision,
    resultingReservationRevision : 0..MaxRevision,
    fencingToken : 1..MaxToken
]

DecisionType == [
    outcome : DecisionOutcomes,
    durableBefore : 0..MaxRevision,
    durableAfter : 0..MaxRevision,
    writerToken : 0..MaxToken,
    canonicalToken : 0..MaxToken,
    canonicalActive : BOOLEAN
]

VARIABLES
    dbHolder,
    dbToken,
    leaseActive,
    nodeUp,
    bootEpoch,
    localBelievesLeader,
    localBoot,
    localToken,
    policy,
    deposited,
    available,
    reserved,
    senderNonce,
    inbox,
    reservations,
    transferReceipts,
    inboxRevision,
    nonceRevision,
    accountRevision,
    reservationRevision,
    depositCount,
    durableVersion,
    proofDepth,
    lastDecision

leaseVars == <<dbHolder, dbToken, leaseActive>>
localVars == <<nodeUp, bootEpoch, localBelievesLeader, localBoot, localToken>>
authorityVars == <<deposited, available, reserved, senderNonce, inbox,
                   reservations, transferReceipts, inboxRevision,
                   nonceRevision, accountRevision, reservationRevision,
                   depositCount, durableVersion>>
vars == <<leaseVars, localVars, policy, authorityVars, proofDepth, lastDecision>>

Decision(outcome, before, after, writerToken, canonicalToken, active) ==
    [outcome |-> outcome,
     durableBefore |-> before,
     durableAfter |-> after,
     writerToken |-> writerToken,
     canonicalToken |-> canonicalToken,
     canonicalActive |-> active]

ZeroAccounts == [account \in Accounts |-> 0]
AllNodesUp == [node \in Nodes |-> TRUE]
ZeroBoots == [node \in Nodes |-> 0]
NoLeaders == [node \in Nodes |-> FALSE]
ZeroTokens == [node \in Nodes |-> 0]
LeaderMap(node) == [candidate \in Nodes |-> candidate = node]
TokenMap(node, token) == [candidate \in Nodes |-> IF candidate = node THEN token ELSE 0]
DualLeaderMap == [node \in Nodes |-> TRUE]
TakeoverTokens == [node \in Nodes |-> IF node = N1 THEN 1 ELSE 2]

InboxIndices == 1..Len(inbox)
ReservationIndices == 1..Len(reservations)
V2Indices == {index \in InboxIndices : inbox[index].kind = "v2"}
V1Indices == {index \in InboxIndices : inbox[index].kind = "v1"}
TxIdsInInbox == {inbox[index].transactionId : index \in InboxIndices}
ReservationTxIds == {reservations[index].transactionId : index \in ReservationIndices}

EntryIndicesFor(tx) ==
    {index \in InboxIndices : inbox[index].transactionId = tx}

ExactDuplicate(tx, payload) ==
    \E index \in EntryIndicesFor(tx) : inbox[index].payload = payload

PayloadConflict(tx, payload) ==
    \E index \in EntryIndicesFor(tx) : inbox[index].payload # payload

SenderV2Indices(sender) ==
    {index \in V2Indices : inbox[index].sender = sender}

SenderV2Nonces(sender) ==
    {inbox[index].nonce : index \in SenderV2Indices(sender)}

LocalWriter(node) ==
    /\ nodeUp[node]
    /\ localBelievesLeader[node]
    /\ localBoot[node] = bootEpoch[node]
    /\ localToken[node] > 0

CanonicalWriter(node) ==
    /\ LocalWriter(node)
    /\ leaseActive
    /\ dbHolder = node
    /\ localToken[node] = dbToken

StaleLocalWriter(node) == LocalWriter(node) /\ ~CanonicalWriter(node)

Init ==
    /\ dbHolder = NoNode
    /\ dbToken = 0
    /\ leaseActive = FALSE
    /\ nodeUp = AllNodesUp
    /\ bootEpoch = ZeroBoots
    /\ localBelievesLeader = NoLeaders
    /\ localBoot = ZeroBoots
    /\ localToken = ZeroTokens
    /\ policy = "legacy"
    /\ deposited = ZeroAccounts
    /\ available = ZeroAccounts
    /\ reserved = ZeroAccounts
    /\ senderNonce = ZeroAccounts
    /\ inbox = << >>
    /\ reservations = << >>
    /\ transferReceipts = << >>
    /\ inboxRevision = 0
    /\ nonceRevision = 0
    /\ accountRevision = 0
    /\ reservationRevision = 0
    /\ depositCount = 0
    /\ durableVersion = 0
    /\ proofDepth = 0
    /\ lastDecision = Decision("none", 0, 0, 0, 0, FALSE)

Acquire(node) ==
    /\ nodeUp[node]
    /\ ~leaseActive
    /\ dbToken < MaxToken
    /\ dbHolder' = node
    /\ dbToken' = dbToken + 1
    /\ leaseActive' = TRUE
    /\ localBelievesLeader' = [localBelievesLeader EXCEPT ![node] = TRUE]
    /\ localBoot' = [localBoot EXCEPT ![node] = bootEpoch[node]]
    /\ localToken' = [localToken EXCEPT ![node] = dbToken + 1]
    /\ UNCHANGED <<nodeUp, bootEpoch, policy, authorityVars>>
    /\ lastDecision' = Decision("acquire", durableVersion, durableVersion,
                                dbToken + 1, dbToken + 1, TRUE)

Release(node) ==
    /\ CanonicalWriter(node)
    /\ leaseActive' = FALSE
    /\ localBelievesLeader' = [localBelievesLeader EXCEPT ![node] = FALSE]
    /\ UNCHANGED <<dbHolder, dbToken, nodeUp, bootEpoch, localBoot,
                    localToken, policy, authorityVars>>
    /\ lastDecision' = Decision("release", durableVersion, durableVersion,
                                localToken[node], dbToken, TRUE)

ExpireLease ==
    /\ leaseActive
    /\ leaseActive' = FALSE
    /\ UNCHANGED <<dbHolder, dbToken, localVars, policy, authorityVars>>
    /\ lastDecision' = Decision("expire", durableVersion, durableVersion,
                                0, dbToken, FALSE)

ObserveLease(node) ==
    LET owns == leaseActive /\ dbHolder = node /\ nodeUp[node]
    IN /\ nodeUp[node]
       /\ localBelievesLeader' = [localBelievesLeader EXCEPT ![node] = owns]
       /\ localBoot' = [localBoot EXCEPT ![node] = bootEpoch[node]]
       /\ localToken' = [localToken EXCEPT ![node] = dbToken]
       /\ UNCHANGED <<leaseVars, nodeUp, bootEpoch, policy, authorityVars>>
       /\ lastDecision' = Decision("observe", durableVersion, durableVersion,
                                   dbToken, dbToken, owns)

Pause(node) ==
    /\ nodeUp[node]
    /\ nodeUp' = [nodeUp EXCEPT ![node] = FALSE]
    /\ UNCHANGED <<leaseVars, bootEpoch, localBelievesLeader,
                    localBoot, localToken, policy, authorityVars>>
    /\ lastDecision' = Decision("pause", durableVersion, durableVersion,
                                localToken[node], dbToken, CanonicalWriter(node))

Resume(node) ==
    /\ ~nodeUp[node]
    /\ nodeUp' = [nodeUp EXCEPT ![node] = TRUE]
    /\ UNCHANGED <<leaseVars, bootEpoch, localBelievesLeader,
                    localBoot, localToken, policy, authorityVars>>
    /\ lastDecision' = Decision("resume", durableVersion, durableVersion,
                                localToken[node], dbToken, FALSE)

Restart(node) ==
    /\ bootEpoch[node] < MaxBootEpoch
    /\ nodeUp' = [nodeUp EXCEPT ![node] = TRUE]
    /\ bootEpoch' = [bootEpoch EXCEPT ![node] = @ + 1]
    /\ localBelievesLeader' = [localBelievesLeader EXCEPT ![node] = FALSE]
    /\ localBoot' = [localBoot EXCEPT ![node] = bootEpoch[node] + 1]
    /\ localToken' = [localToken EXCEPT ![node] = 0]
    /\ UNCHANGED <<leaseVars, policy, authorityVars>>
    /\ lastDecision' = Decision("restart", durableVersion, durableVersion,
                                0, dbToken, FALSE)

EnableTransferPolicy ==
    /\ policy = "legacy"
    /\ Len(inbox) = 0
    /\ policy' = "transfer"
    /\ UNCHANGED <<leaseVars, localVars, authorityVars>>
    /\ lastDecision' = Decision("control", durableVersion, durableVersion,
                                0, dbToken, leaseActive)

VerifiedDeposit(node, account, amount) ==
    /\ CanonicalWriter(node)
    /\ amount \in 1..MaxAmount
    /\ deposited[account] + amount <= MaxBalance
    /\ available[account] + amount <= MaxBalance
    /\ deposited' = [deposited EXCEPT ![account] = @ + amount]
    /\ available' = [available EXCEPT ![account] = @ + amount]
    /\ accountRevision' = accountRevision + 1
    /\ depositCount' = depositCount + 1
    /\ durableVersion' = durableVersion + 1
    /\ UNCHANGED <<leaseVars, localVars, policy, reserved, senderNonce,
                    inbox, reservations, transferReceipts, inboxRevision,
                    nonceRevision, reservationRevision>>
    /\ lastDecision' = Decision("deposit", durableVersion, durableVersion + 1,
                                localToken[node], dbToken, CanonicalWriter(node))

V1Entry(sequence, tx, sender, payload, token) ==
    [sequence |-> sequence,
     transactionId |-> tx,
     kind |-> "v1",
     sender |-> sender,
     payload |-> payload,
     nonce |-> 0,
     cost |-> 0,
     fencingToken |-> token]

V2Entry(sequence, tx, sender, payload, nonce, cost, token) ==
    [sequence |-> sequence,
     transactionId |-> tx,
     kind |-> "v2",
     sender |-> sender,
     payload |-> payload,
     nonce |-> nonce,
     cost |-> cost,
     fencingToken |-> token]

Reservation(sequence, tx, sender, cost, previous, token) ==
    [sequence |-> sequence,
     transactionId |-> tx,
     sender |-> sender,
     cost |-> cost,
     previous |-> previous,
     fencingToken |-> token]

Receipt(sequence, tx, sender, cost, previous, token,
        previousInbox, previousNonce, previousAccount, previousReservation) ==
    [sequence |-> sequence,
     transactionId |-> tx,
     sender |-> sender,
     cost |-> cost,
     previous |-> previous,
     previousInboxRevision |-> previousInbox,
     resultingInboxRevision |-> previousInbox + 1,
     previousNonceRevision |-> previousNonce,
     resultingNonceRevision |-> previousNonce + 1,
     previousAccountRevision |-> previousAccount,
     resultingAccountRevision |-> previousAccount + 1,
     previousReservationRevision |-> previousReservation,
     resultingReservationRevision |-> previousReservation + 1,
     fencingToken |-> token]

AdmitV1(node, sender, tx, payload) ==
    LET sequence == Len(inbox) + 1
    IN /\ CanonicalWriter(node)
       /\ policy = "legacy"
       /\ tx \notin TxIdsInInbox
       /\ Len(inbox) < MaxEntries
       /\ inbox' = Append(inbox,
                          V1Entry(sequence, tx, sender, payload, localToken[node]))
       /\ inboxRevision' = inboxRevision + 1
       /\ durableVersion' = durableVersion + 1
       /\ UNCHANGED <<leaseVars, localVars, policy, deposited, available,
                       reserved, senderNonce, reservations, transferReceipts,
                       nonceRevision, accountRevision, reservationRevision,
                       depositCount>>
       /\ lastDecision' = Decision("v1_admitted", durableVersion,
                                   durableVersion + 1, localToken[node], dbToken,
                                   CanonicalWriter(node))

AuthenticatedV2(node, sender, tx, payload, amount, fee, nonce) ==
    LET cost == amount + fee
        sequence == Len(inbox) + 1
        reservation == Reservation(sequence, tx, sender, cost,
                                   Len(reservations), localToken[node])
        receipt == Receipt(sequence, tx, sender, cost,
                          Len(transferReceipts), localToken[node],
                          inboxRevision, nonceRevision, accountRevision,
                          reservationRevision)
    IN /\ CanonicalWriter(node)
       /\ policy = "transfer"
       /\ tx \notin TxIdsInInbox
       /\ Len(inbox) < MaxEntries
       /\ amount \in 1..MaxAmount
       /\ fee \in 0..MaxAmount
       /\ cost <= MaxBalance
       /\ nonce = senderNonce[sender] + 1
       /\ nonce <= MaxNonce
       /\ EnableBalanceGuardMutant \/ available[sender] >= cost
       /\ inbox' = Append(inbox,
                          V2Entry(sequence, tx, sender, payload, nonce, cost,
                                  localToken[node]))
       /\ reservations' = Append(reservations, reservation)
       /\ transferReceipts' = Append(transferReceipts, receipt)
       /\ available' = [available EXCEPT ![sender] = @ - cost]
       /\ reserved' = [reserved EXCEPT ![sender] = @ + cost]
       /\ senderNonce' = [senderNonce EXCEPT ![sender] = nonce]
       /\ inboxRevision' = inboxRevision + 1
       /\ nonceRevision' = nonceRevision + 1
       /\ accountRevision' = accountRevision + 1
       /\ reservationRevision' = reservationRevision + 1
       /\ durableVersion' = durableVersion + 1
       /\ UNCHANGED <<leaseVars, localVars, policy, deposited, depositCount>>
       /\ lastDecision' = Decision("v2_reserved", durableVersion,
                                   durableVersion + 1, localToken[node], dbToken,
                                   CanonicalWriter(node))

RejectNoMutation(node, outcome) ==
    /\ LocalWriter(node)
    /\ outcome \in RejectOutcomes
    /\ UNCHANGED <<leaseVars, localVars, policy, authorityVars>>
    /\ lastDecision' = Decision(outcome, durableVersion, durableVersion,
                                localToken[node], dbToken, CanonicalWriter(node))

RejectDuplicate(node, tx, payload) ==
    /\ ExactDuplicate(tx, payload)
    /\ RejectNoMutation(node, "duplicate")

RejectPayloadConflict(node, tx, payload) ==
    /\ PayloadConflict(tx, payload)
    /\ RejectNoMutation(node, "payload_conflict")

RejectV1Disabled(node, tx) ==
    /\ policy = "transfer"
    /\ tx \notin TxIdsInInbox
    /\ RejectNoMutation(node, "v1_disabled")

RejectV2Disabled(node, tx) ==
    /\ policy = "legacy"
    /\ tx \notin TxIdsInInbox
    /\ RejectNoMutation(node, "v2_disabled")

RejectNonceReplay(node, sender, tx, nonce) ==
    /\ policy = "transfer"
    /\ tx \notin TxIdsInInbox
    /\ nonce \in 0..MaxNonce
    /\ nonce < senderNonce[sender] + 1
    /\ RejectNoMutation(node, "nonce_replay")

RejectNonceGap(node, sender, tx, nonce) ==
    /\ policy = "transfer"
    /\ tx \notin TxIdsInInbox
    /\ nonce \in 0..MaxNonce
    /\ nonce > senderNonce[sender] + 1
    /\ RejectNoMutation(node, "nonce_gap")

RejectInsufficientBalance(node, sender, tx, amount, fee, nonce) ==
    LET cost == amount + fee
    IN /\ policy = "transfer"
       /\ tx \notin TxIdsInInbox
       /\ amount \in 1..MaxAmount
       /\ fee \in 0..MaxAmount
       /\ nonce = senderNonce[sender] + 1
       /\ cost > available[sender]
       /\ RejectNoMutation(node, "insufficient_balance")

RejectInboxFull(node, tx) ==
    /\ tx \notin TxIdsInInbox
    /\ Len(inbox) = MaxEntries
    /\ RejectNoMutation(node, "inbox_full")

RejectStaleFence(node) ==
    /\ StaleLocalWriter(node)
    /\ RejectNoMutation(node, "stale_fence")

AcquireAny == \E node \in Nodes : Acquire(node)
ReleaseAny == \E node \in Nodes : Release(node)
ObserveAny == \E node \in Nodes : ObserveLease(node)
PauseAny == \E node \in Nodes : Pause(node)
ResumeAny == \E node \in Nodes : Resume(node)
RestartAny == \E node \in Nodes : Restart(node)
DepositAny ==
    \E node \in Nodes, account \in Accounts, amount \in 1..MaxAmount :
        VerifiedDeposit(node, account, amount)
AdmitV1Any ==
    \E node \in Nodes, sender \in Accounts, tx \in TxIds, payload \in Payloads :
        AdmitV1(node, sender, tx, payload)
AdmitV2Any ==
    \E node \in Nodes, sender \in Accounts, tx \in TxIds,
       payload \in Payloads, amount \in 1..MaxAmount,
       fee \in 0..MaxAmount, nonce \in 1..MaxNonce :
        AuthenticatedV2(node, sender, tx, payload, amount, fee, nonce)
RejectDuplicateAny ==
    \E node \in Nodes, tx \in TxIds, payload \in Payloads :
        RejectDuplicate(node, tx, payload)
RejectConflictAny ==
    \E node \in Nodes, tx \in TxIds, payload \in Payloads :
        RejectPayloadConflict(node, tx, payload)
RejectV1DisabledAny ==
    \E node \in Nodes, tx \in TxIds : RejectV1Disabled(node, tx)
RejectV2DisabledAny ==
    \E node \in Nodes, tx \in TxIds : RejectV2Disabled(node, tx)
RejectReplayAny ==
    \E node \in Nodes, sender \in Accounts, tx \in TxIds,
       nonce \in 0..MaxNonce : RejectNonceReplay(node, sender, tx, nonce)
RejectGapAny ==
    \E node \in Nodes, sender \in Accounts, tx \in TxIds,
       nonce \in 0..MaxNonce : RejectNonceGap(node, sender, tx, nonce)
RejectBalanceAny ==
    \E node \in Nodes, sender \in Accounts, tx \in TxIds,
       amount \in 1..MaxAmount, fee \in 0..MaxAmount,
       nonce \in 1..MaxNonce :
        RejectInsufficientBalance(node, sender, tx, amount, fee, nonce)
RejectFullAny ==
    \E node \in Nodes, tx \in TxIds : RejectInboxFull(node, tx)
RejectStaleAny == \E node \in Nodes : RejectStaleFence(node)

Next ==
    \/ AcquireAny
    \/ ReleaseAny
    \/ ExpireLease
    \/ ObserveAny
    \/ PauseAny
    \/ ResumeAny
    \/ RestartAny
    \/ EnableTransferPolicy
    \/ DepositAny
    \/ AdmitV1Any
    \/ AdmitV2Any
    \/ RejectDuplicateAny
    \/ RejectConflictAny
    \/ RejectV1DisabledAny
    \/ RejectV2DisabledAny
    \/ RejectReplayAny
    \/ RejectGapAny
    \/ RejectBalanceAny
    \/ RejectFullAny
    \/ RejectStaleAny

ReachableNext ==
    /\ proofDepth < MaxProofDepth
    /\ Next
    /\ proofDepth' = proofDepth + 1

ConsecutionNext ==
    /\ proofDepth = 0
    /\ Next
    /\ proofDepth' = 1

ReachableSpec == Init /\ [][ReachableNext]_vars
Stop == UNCHANGED vars

TypeOK ==
    /\ dbHolder \in Nodes \union {NoNode}
    /\ dbToken \in 0..MaxToken
    /\ leaseActive \in BOOLEAN
    /\ nodeUp \in [Nodes -> BOOLEAN]
    /\ bootEpoch \in [Nodes -> 0..MaxBootEpoch]
    /\ localBelievesLeader \in [Nodes -> BOOLEAN]
    /\ localBoot \in [Nodes -> 0..MaxBootEpoch]
    /\ localToken \in [Nodes -> 0..MaxToken]
    /\ policy \in Policies
    /\ deposited \in [Accounts -> 0..MaxBalance]
    /\ available \in [Accounts -> (-MaxCost)..MaxBalance]
    /\ reserved \in [Accounts -> 0..MaxBalance]
    /\ senderNonce \in [Accounts -> 0..MaxNonce]
    /\ inbox \in Seq(EntryType)
    /\ Len(inbox) <= MaxEntries
    /\ reservations \in Seq(ReservationType)
    /\ Len(reservations) <= MaxEntries
    /\ transferReceipts \in Seq(ReceiptType)
    /\ Len(transferReceipts) <= MaxEntries
    /\ inboxRevision \in 0..MaxRevision
    /\ nonceRevision \in 0..MaxRevision
    /\ accountRevision \in 0..MaxRevision
    /\ reservationRevision \in 0..MaxRevision
    /\ depositCount \in 0..MaxRevision
    /\ durableVersion \in 0..MaxRevision
    /\ proofDepth \in 0..MaxProofDepth
    /\ lastDecision \in DecisionType

SingleAuthoritativeWriter ==
    Cardinality({node \in Nodes : CanonicalWriter(node)}) <= 1

BalancesNonNegative ==
    \A account \in Accounts :
        available[account] >= 0 /\ reserved[account] >= 0

BalanceConservation ==
    \A account \in Accounts :
        available[account] + reserved[account] = deposited[account]

AdmissionFIFO ==
    \A index \in InboxIndices : inbox[index].sequence = index

NoDuplicateTransactionIds ==
    \A left, right \in InboxIndices :
        left # right => inbox[left].transactionId # inbox[right].transactionId

ReservationBijection ==
    /\ Len(reservations) = Cardinality(V2Indices)
    /\ Len(transferReceipts) = Len(reservations)
    /\ \A index \in ReservationIndices :
        LET reservation == reservations[index]
            receipt == transferReceipts[index]
        IN /\ reservation.sequence = index
           /\ receipt.sequence = index
           /\ reservation.transactionId = receipt.transactionId
           /\ reservation.sender = receipt.sender
           /\ reservation.cost = receipt.cost
           /\ \E inboxIndex \in V2Indices :
                  /\ inbox[inboxIndex].transactionId = reservation.transactionId
                  /\ inbox[inboxIndex].sequence = reservation.sequence
                  /\ inbox[inboxIndex].sender = reservation.sender
                  /\ inbox[inboxIndex].cost = reservation.cost

V1NeverReserved ==
    \A index \in V1Indices :
        inbox[index].transactionId \notin ReservationTxIds

PolicyVersionIsolation ==
    /\ (policy = "legacy" => \A index \in InboxIndices : inbox[index].kind = "v1")
    /\ (policy = "transfer" => \A index \in InboxIndices : inbox[index].kind = "v2")

SenderNonceContiguous ==
    \A sender \in Accounts :
        /\ senderNonce[sender] = Cardinality(SenderV2Indices(sender))
        /\ SenderV2Nonces(sender) = 1..senderNonce[sender]

RevisionAccounting ==
    /\ inboxRevision = Len(inbox)
    /\ nonceRevision = Len(reservations)
    /\ reservationRevision = Len(reservations)
    /\ accountRevision = depositCount + Len(reservations)
    /\ durableVersion = depositCount + Len(inbox)

AtomicTransferRevisions ==
    \A index \in 1..Len(transferReceipts) :
        LET receipt == transferReceipts[index]
        IN /\ receipt.resultingInboxRevision = receipt.previousInboxRevision + 1
           /\ receipt.resultingNonceRevision = receipt.previousNonceRevision + 1
           /\ receipt.resultingAccountRevision = receipt.previousAccountRevision + 1
           /\ receipt.resultingReservationRevision =
                  receipt.previousReservationRevision + 1
           /\ receipt.resultingNonceRevision = index
           /\ receipt.resultingReservationRevision = index

ReceiptLinksConsistent ==
    /\ \A index \in ReservationIndices : reservations[index].previous = index - 1
    /\ \A index \in 1..Len(transferReceipts) :
        transferReceipts[index].previous = index - 1
    /\ \A index \in 2..Len(transferReceipts) :
        transferReceipts[index - 1].fencingToken
            <= transferReceipts[index].fencingToken

RejectedDecisionsDoNotMutate ==
    lastDecision.outcome \in RejectOutcomes =>
        lastDecision.durableBefore = lastDecision.durableAfter

ControlDecisionsPreserveAuthority ==
    lastDecision.outcome \in ControlOutcomes =>
        lastDecision.durableBefore = lastDecision.durableAfter

MutationRevisionAccounting ==
    IF lastDecision.outcome \in MutationOutcomes
    THEN /\ lastDecision.durableAfter = lastDecision.durableBefore + 1
         /\ durableVersion = lastDecision.durableAfter
    ELSE lastDecision.durableAfter = lastDecision.durableBefore

OnlyCurrentFenceMayMutate ==
    lastDecision.outcome \in MutationOutcomes =>
        /\ lastDecision.canonicalActive
        /\ lastDecision.writerToken = lastDecision.canonicalToken

SafetyInvariant ==
    /\ TypeOK
    /\ SingleAuthoritativeWriter
    /\ BalancesNonNegative
    /\ BalanceConservation
    /\ AdmissionFIFO
    /\ NoDuplicateTransactionIds
    /\ ReservationBijection
    /\ V1NeverReserved
    /\ PolicyVersionIsolation
    /\ SenderNonceContiguous
    /\ RevisionAccounting
    /\ AtomicTransferRevisions
    /\ ReceiptLinksConsistent
    /\ RejectedDecisionsDoNotMutate
    /\ ControlDecisionsPreserveAuthority
    /\ MutationRevisionAccounting
    /\ OnlyCurrentFenceMayMutate

LeaderOne ==
    /\ dbHolder = N1
    /\ dbToken = 1
    /\ leaseActive = TRUE
    /\ nodeUp = AllNodesUp
    /\ bootEpoch = ZeroBoots
    /\ localBelievesLeader = LeaderMap(N1)
    /\ localBoot = ZeroBoots
    /\ localToken = TokenMap(N1, 1)

LeaderTwoAfterTakeover ==
    /\ dbHolder = N2
    /\ dbToken = 2
    /\ leaseActive = TRUE
    /\ nodeUp = AllNodesUp
    /\ bootEpoch = ZeroBoots
    /\ localBelievesLeader = DualLeaderMap
    /\ localBoot = ZeroBoots
    /\ localToken = TakeoverTokens

FundedHarness ==
    /\ LeaderOne
    /\ policy = "transfer"
    /\ deposited = [account \in Accounts |-> IF account = A1 THEN 2 ELSE 0]
    /\ available = deposited
    /\ reserved = ZeroAccounts
    /\ senderNonce = ZeroAccounts
    /\ inbox = << >>
    /\ reservations = << >>
    /\ transferReceipts = << >>
    /\ inboxRevision = 0
    /\ nonceRevision = 0
    /\ accountRevision = 1
    /\ reservationRevision = 0
    /\ depositCount = 1
    /\ durableVersion = 1
    /\ proofDepth = 0
    /\ lastDecision = Decision("deposit", 0, 1, 1, 1, TRUE)

FirstV2Entry == V2Entry(1, T1, A1, P1, 1, 1, 1)
FirstReservation == Reservation(1, T1, A1, 1, 0, 1)
FirstReceipt == Receipt(1, T1, A1, 1, 0, 1, 0, 0, 1, 0)

ReservedHarnessAuthority ==
    /\ policy = "transfer"
    /\ deposited = [account \in Accounts |-> IF account = A1 THEN 2 ELSE 0]
    /\ available = [account \in Accounts |-> IF account = A1 THEN 1 ELSE 0]
    /\ reserved = [account \in Accounts |-> IF account = A1 THEN 1 ELSE 0]
    /\ senderNonce = [account \in Accounts |-> IF account = A1 THEN 1 ELSE 0]
    /\ inbox = <<FirstV2Entry>>
    /\ reservations = <<FirstReservation>>
    /\ transferReceipts = <<FirstReceipt>>
    /\ inboxRevision = 1
    /\ nonceRevision = 1
    /\ accountRevision = 2
    /\ reservationRevision = 1
    /\ depositCount = 1
    /\ durableVersion = 2

ReservedHarness ==
    /\ LeaderOne
    /\ ReservedHarnessAuthority
    /\ proofDepth = 0
    /\ lastDecision = Decision("v2_reserved", 1, 2, 1, 1, TRUE)

TakeoverHarness ==
    /\ LeaderTwoAfterTakeover
    /\ ReservedHarnessAuthority
    /\ proofDepth = 0
    /\ lastDecision = Decision("acquire", 2, 2, 2, 2, TRUE)

LegacyHarness ==
    /\ LeaderOne
    /\ policy = "legacy"
    /\ deposited = ZeroAccounts
    /\ available = ZeroAccounts
    /\ reserved = ZeroAccounts
    /\ senderNonce = ZeroAccounts
    /\ inbox = <<V1Entry(1, T1, A1, P1, 1)>>
    /\ reservations = << >>
    /\ transferReceipts = << >>
    /\ inboxRevision = 1
    /\ nonceRevision = 0
    /\ accountRevision = 0
    /\ reservationRevision = 0
    /\ depositCount = 0
    /\ durableVersion = 1
    /\ proofDepth = 0
    /\ lastDecision = Decision("v1_admitted", 0, 1, 1, 1, TRUE)

ConsecutionInit ==
    Init \/ FundedHarness \/ ReservedHarness \/ TakeoverHarness \/ LegacyHarness

=============================================================================
