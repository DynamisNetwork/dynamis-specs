---------------------- MODULE HummingbirdBlockInclusion ----------------------
\* Bounded model for Hummingbird's V10 fenced transfer-block inclusion.
\*
\* ExecutedTransfer models V9-authenticated, balance-reserved, executed input.
\* Block and receipt identifiers model collision-free domain-separated BLAKE3
\* values. The model checks transition design; it does not prove Java, SQL,
\* PostgreSQL, BLAKE3, ML-DSA, or network implementation correctness.

EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS
    Nodes,
    Senders,
    TxIds,
    NoNode,
    NoTx,
    N1,
    N2,
    A1,
    A2,
    T1,
    T2,
    T3,
    MaxToken,
    MaxBootEpoch,
    MaxBlocks,
    MaxProofDepth,
    EnableInclusionGuardMutant

ASSUME /\ Nodes = {N1, N2}
       /\ Senders = {A1, A2}
       /\ TxIds = {T1, T2, T3}
       /\ N1 # N2
       /\ A1 # A2
       /\ T1 # T2 /\ T1 # T3 /\ T2 # T3
       /\ NoNode \notin Nodes
       /\ NoTx \notin TxIds
       /\ Nodes \cap Senders = {}
       /\ Nodes \cap TxIds = {}
       /\ Senders \cap TxIds = {}
       /\ MaxToken >= 2
       /\ MaxBootEpoch >= 1
       /\ MaxBlocks >= 4
       /\ MaxProofDepth >= 1
       /\ EnableInclusionGuardMutant \in BOOLEAN

TransferIndices == 1..3
EntryStatuses == {"executed_pending_block", "included_pending_settlement"}
ReservationStatuses == {"executed_fee_escrowed", "included_fee_escrowed"}
BlockKinds == {"heartbeat", "transfer"}
MutationOutcomes == {"include", "heartbeat"}
ControlOutcomes == {"none", "acquire", "release", "expire", "observe",
                    "pause", "resume", "restart", "failover"}
RejectOutcomes == {"stale_fence", "state_conflict", "idempotent_retry"}
DecisionOutcomes == MutationOutcomes \union ControlOutcomes \union RejectOutcomes

TxAt(index) == CASE index = 1 -> T1
                    [] index = 2 -> T2
                    [] OTHER -> T3

SenderAt(index) == CASE index = 1 -> A1
                        [] index = 2 -> A2
                        [] OTHER -> A1

FeeAt(index) == 1
InitialFeeEscrow == 3

BlockType == [
    height : 1..MaxBlocks,
    hash : 1..MaxBlocks,
    parentHash : 0..MaxBlocks,
    l2Sequence : 1..MaxBlocks,
    kind : BlockKinds,
    admissionSequence : 0..3,
    transactionId : TxIds \union {NoTx},
    fencingToken : 1..MaxToken,
    producerNode : Nodes,
    producerBoot : 0..MaxBootEpoch
]

AppendReceiptType == [
    blockHeight : 1..MaxBlocks,
    blockHash : 1..MaxBlocks,
    parentHash : 0..MaxBlocks,
    l2Sequence : 1..MaxBlocks,
    previousReceipt : 0..MaxBlocks,
    fencingToken : 1..MaxToken,
    producerNode : Nodes,
    producerBoot : 0..MaxBootEpoch
]

InclusionReceiptType == [
    receiptSequence : 1..3,
    admissionSequence : 1..3,
    transactionId : TxIds,
    sender : Senders,
    fee : 1..1,
    blockHeight : 1..MaxBlocks,
    blockHash : 1..MaxBlocks,
    parentHash : 0..MaxBlocks,
    l2Sequence : 1..MaxBlocks,
    executionReceipt : 1..3,
    previousReceipt : 0..3,
    fencingToken : 1..MaxToken,
    producerNode : Nodes,
    producerBoot : 0..MaxBootEpoch
]

DecisionType == [
    outcome : DecisionOutcomes,
    durableBefore : 0..MaxBlocks,
    durableAfter : 0..MaxBlocks,
    headBefore : 0..MaxBlocks,
    headAfter : 0..MaxBlocks,
    receiptBefore : 0..3,
    receiptAfter : 0..3,
    statusBefore : 0..3,
    statusAfter : 0..3,
    writerToken : 0..MaxToken,
    canonicalToken : 0..MaxToken,
    canonicalActive : BOOLEAN,
    admissionSequence : 0..3,
    pendingBefore : BOOLEAN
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
    inboxStatus,
    reservationStatus,
    blocks,
    appendReceipts,
    inclusionReceipts,
    headHeight,
    headHash,
    l2Sequence,
    headRevision,
    lastIncludedSequence,
    inclusionCount,
    inclusionRevision,
    inboxStatusRevision,
    reservationStatusRevision,
    feeEscrow,
    durableVersion,
    proofDepth,
    failoverUsed,
    lastDecision

leaseVars == <<dbHolder, dbToken, leaseActive>>
localVars == <<nodeUp, bootEpoch, localBelievesLeader, localBoot, localToken>>
chainVars == <<blocks, appendReceipts, inclusionReceipts, headHeight,
               headHash, l2Sequence, headRevision, lastIncludedSequence,
               inclusionCount, inclusionRevision, inboxStatusRevision,
               reservationStatusRevision>>
durableVars == <<inboxStatus, reservationStatus, chainVars, feeEscrow,
                 durableVersion>>
vars == <<leaseVars, localVars, durableVars, proofDepth, failoverUsed,
          lastDecision>>

Decision(outcome, durableBefore, durableAfter, headBefore, headAfter,
         receiptBefore, receiptAfter, statusBefore, statusAfter, writerToken,
         canonicalToken, canonicalActive, admissionSequence, pendingBefore) ==
    [outcome |-> outcome,
     durableBefore |-> durableBefore,
     durableAfter |-> durableAfter,
     headBefore |-> headBefore,
     headAfter |-> headAfter,
     receiptBefore |-> receiptBefore,
     receiptAfter |-> receiptAfter,
     statusBefore |-> statusBefore,
     statusAfter |-> statusAfter,
     writerToken |-> writerToken,
     canonicalToken |-> canonicalToken,
     canonicalActive |-> canonicalActive,
     admissionSequence |-> admissionSequence,
     pendingBefore |-> pendingBefore]

NoOpDecision == Decision("none", 0, 0, 0, 0, 0, 0, 0, 0,
                         0, 0, FALSE, 0, TRUE)

AllNodesUp == [node \in Nodes |-> TRUE]
ZeroBoots == [node \in Nodes |-> 0]
NoLeaders == [node \in Nodes |-> FALSE]
ZeroTokens == [node \in Nodes |-> 0]
LeaderMap(node) == [candidate \in Nodes |-> candidate = node]
TokenMap(node, token) ==
    [candidate \in Nodes |-> IF candidate = node THEN token ELSE 0]
DualLeaderMap == [node \in Nodes |-> TRUE]
TakeoverTokens == [node \in Nodes |-> IF node = N1 THEN 1 ELSE 2]
ExecutedEntries == [index \in TransferIndices |-> "executed_pending_block"]
ExecutedReservations == [index \in TransferIndices |-> "executed_fee_escrowed"]

BlockIndices == 1..Len(blocks)
AppendReceiptIndices == 1..Len(appendReceipts)
InclusionReceiptIndices == 1..Len(inclusionReceipts)
TransferBlockIndices == {index \in BlockIndices : blocks[index].kind = "transfer"}
PendingIndices ==
    {index \in TransferIndices : inboxStatus[index] = "executed_pending_block"}
IncludedTxIds ==
    {inclusionReceipts[index].transactionId : index \in InclusionReceiptIndices}
AnyExecutedPending == PendingIndices # {}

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

TransferBlock(height, index, token, node, boot) ==
    [height |-> height,
     hash |-> height,
     parentHash |-> height - 1,
     l2Sequence |-> height,
     kind |-> "transfer",
     admissionSequence |-> index,
     transactionId |-> TxAt(index),
     fencingToken |-> token,
     producerNode |-> node,
     producerBoot |-> boot]

HeartbeatBlock(height, token, node, boot) ==
    [height |-> height,
     hash |-> height,
     parentHash |-> height - 1,
     l2Sequence |-> height,
     kind |-> "heartbeat",
     admissionSequence |-> 0,
     transactionId |-> NoTx,
     fencingToken |-> token,
     producerNode |-> node,
     producerBoot |-> boot]

AppendReceipt(block, previous) ==
    [blockHeight |-> block.height,
     blockHash |-> block.hash,
     parentHash |-> block.parentHash,
     l2Sequence |-> block.l2Sequence,
     previousReceipt |-> previous,
     fencingToken |-> block.fencingToken,
     producerNode |-> block.producerNode,
     producerBoot |-> block.producerBoot]

InclusionReceipt(receiptSequence, index, block, previous) ==
    [receiptSequence |-> receiptSequence,
     admissionSequence |-> index,
     transactionId |-> TxAt(index),
     sender |-> SenderAt(index),
     fee |-> FeeAt(index),
     blockHeight |-> block.height,
     blockHash |-> block.hash,
     parentHash |-> block.parentHash,
     l2Sequence |-> block.l2Sequence,
     executionReceipt |-> index,
     previousReceipt |-> previous,
     fencingToken |-> block.fencingToken,
     producerNode |-> block.producerNode,
     producerBoot |-> block.producerBoot]

Init ==
    /\ dbHolder = NoNode
    /\ dbToken = 0
    /\ leaseActive = FALSE
    /\ nodeUp = AllNodesUp
    /\ bootEpoch = ZeroBoots
    /\ localBelievesLeader = NoLeaders
    /\ localBoot = ZeroBoots
    /\ localToken = ZeroTokens
    /\ inboxStatus = ExecutedEntries
    /\ reservationStatus = ExecutedReservations
    /\ blocks = << >>
    /\ appendReceipts = << >>
    /\ inclusionReceipts = << >>
    /\ headHeight = 0
    /\ headHash = 0
    /\ l2Sequence = 0
    /\ headRevision = 0
    /\ lastIncludedSequence = 0
    /\ inclusionCount = 0
    /\ inclusionRevision = 0
    /\ inboxStatusRevision = 0
    /\ reservationStatusRevision = 0
    /\ feeEscrow = InitialFeeEscrow
    /\ durableVersion = 0
    /\ proofDepth = 0
    /\ failoverUsed = FALSE
    /\ lastDecision = NoOpDecision

ControlDecision(outcome, writerToken, active) ==
    Decision(outcome, durableVersion, durableVersion, headRevision,
             headRevision, inclusionRevision, inclusionRevision,
             inboxStatusRevision, inboxStatusRevision, writerToken, dbToken,
             active, 0, AnyExecutedPending)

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
    /\ UNCHANGED <<nodeUp, bootEpoch, durableVars, failoverUsed>>
    /\ lastDecision' = Decision("acquire", durableVersion, durableVersion,
           headRevision, headRevision, inclusionRevision, inclusionRevision,
           inboxStatusRevision, inboxStatusRevision, dbToken + 1,
           dbToken + 1, TRUE, 0, AnyExecutedPending)

Release(node) ==
    /\ CanonicalWriter(node)
    /\ leaseActive' = FALSE
    /\ localBelievesLeader' = [localBelievesLeader EXCEPT ![node] = FALSE]
    /\ UNCHANGED <<dbHolder, dbToken, nodeUp, bootEpoch, localBoot,
                    localToken, durableVars, failoverUsed>>
    /\ lastDecision' = ControlDecision("release", localToken[node], TRUE)

ExpireLease ==
    /\ leaseActive
    /\ leaseActive' = FALSE
    /\ UNCHANGED <<dbHolder, dbToken, localVars, durableVars, failoverUsed>>
    /\ lastDecision' = ControlDecision("expire", 0, FALSE)

ObserveLease(node) ==
    LET owns == leaseActive /\ dbHolder = node /\ nodeUp[node]
    IN /\ nodeUp[node]
       /\ localBelievesLeader' = [localBelievesLeader EXCEPT ![node] = owns]
       /\ localBoot' = [localBoot EXCEPT ![node] = bootEpoch[node]]
       /\ localToken' = [localToken EXCEPT ![node] = dbToken]
       /\ UNCHANGED <<leaseVars, nodeUp, bootEpoch, durableVars, failoverUsed>>
       /\ lastDecision' = ControlDecision("observe", dbToken, owns)

Pause(node) ==
    /\ nodeUp[node]
    /\ nodeUp' = [nodeUp EXCEPT ![node] = FALSE]
    /\ UNCHANGED <<leaseVars, bootEpoch, localBelievesLeader, localBoot,
                    localToken, durableVars, failoverUsed>>
    /\ lastDecision' = ControlDecision(
           "pause", localToken[node], CanonicalWriter(node))

Resume(node) ==
    /\ ~nodeUp[node]
    /\ nodeUp' = [nodeUp EXCEPT ![node] = TRUE]
    /\ UNCHANGED <<leaseVars, bootEpoch, localBelievesLeader, localBoot,
                    localToken, durableVars, failoverUsed>>
    /\ lastDecision' = ControlDecision("resume", localToken[node], FALSE)

Restart(node) ==
    /\ bootEpoch[node] < MaxBootEpoch
    /\ nodeUp' = [nodeUp EXCEPT ![node] = TRUE]
    /\ bootEpoch' = [bootEpoch EXCEPT ![node] = @ + 1]
    /\ localBelievesLeader' = [localBelievesLeader EXCEPT ![node] = FALSE]
    /\ localBoot' = [localBoot EXCEPT ![node] = bootEpoch[node] + 1]
    /\ localToken' = [localToken EXCEPT ![node] = 0]
    /\ UNCHANGED <<leaseVars, durableVars, failoverUsed>>
    /\ lastDecision' = ControlDecision("restart", 0, FALSE)

FailoverLeaderOne ==
    /\ ~failoverUsed
    /\ CanonicalWriter(N1)
    /\ nodeUp[N2]
    /\ leaseActive' = FALSE
    /\ nodeUp' = [nodeUp EXCEPT ![N1] = FALSE]
    /\ failoverUsed' = TRUE
    /\ UNCHANGED <<dbHolder, dbToken, bootEpoch, localBelievesLeader,
                    localBoot, localToken, durableVars>>
    /\ lastDecision' = ControlDecision("failover", localToken[N1], TRUE)

CommittedInclusionGuard(index) ==
    /\ index = lastIncludedSequence + 1
    /\ index \in TransferIndices
    /\ inboxStatus[index] = "executed_pending_block"
    /\ reservationStatus[index] = "executed_fee_escrowed"
    /\ TxAt(index) \notin IncludedTxIds

IncludeTransfer(node, index) ==
    LET height == headHeight + 1
        block == TransferBlock(
            height, index, localToken[node], node, bootEpoch[node])
        appendReceipt == AppendReceipt(block, Len(appendReceipts))
        inclusionReceipt == InclusionReceipt(
            Len(inclusionReceipts) + 1, index, block,
            Len(inclusionReceipts))
    IN /\ CanonicalWriter(node)
       /\ Len(blocks) < MaxBlocks
       /\ index \in TransferIndices
       /\ EnableInclusionGuardMutant \/ CommittedInclusionGuard(index)
       /\ inboxStatus' = [inboxStatus EXCEPT
              ![index] = "included_pending_settlement"]
       /\ reservationStatus' = [reservationStatus EXCEPT
              ![index] = "included_fee_escrowed"]
       /\ blocks' = Append(blocks, block)
       /\ appendReceipts' = Append(appendReceipts, appendReceipt)
       /\ inclusionReceipts' = Append(inclusionReceipts, inclusionReceipt)
       /\ headHeight' = height
       /\ headHash' = block.hash
       /\ l2Sequence' = block.l2Sequence
       /\ headRevision' = headRevision + 1
       /\ lastIncludedSequence' = index
       /\ inclusionCount' = inclusionCount + 1
       /\ inclusionRevision' = inclusionRevision + 1
       /\ inboxStatusRevision' = inboxStatusRevision + 1
       /\ reservationStatusRevision' = reservationStatusRevision + 1
       /\ durableVersion' = durableVersion + 1
       /\ UNCHANGED <<leaseVars, localVars, feeEscrow, failoverUsed>>
       /\ lastDecision' = Decision("include", durableVersion,
              durableVersion + 1, headRevision, headRevision + 1,
              inclusionRevision, inclusionRevision + 1,
              inboxStatusRevision, inboxStatusRevision + 1,
              localToken[node], dbToken, CanonicalWriter(node), index,
              AnyExecutedPending)

AppendHeartbeat(node) ==
    LET height == headHeight + 1
        block == HeartbeatBlock(
            height, localToken[node], node, bootEpoch[node])
        receipt == AppendReceipt(block, Len(appendReceipts))
    IN /\ CanonicalWriter(node)
       /\ Len(blocks) < MaxBlocks
       /\ ~AnyExecutedPending
       /\ blocks' = Append(blocks, block)
       /\ appendReceipts' = Append(appendReceipts, receipt)
       /\ headHeight' = height
       /\ headHash' = block.hash
       /\ l2Sequence' = block.l2Sequence
       /\ headRevision' = headRevision + 1
       /\ durableVersion' = durableVersion + 1
       /\ UNCHANGED <<leaseVars, localVars, inboxStatus, reservationStatus,
                       inclusionReceipts, lastIncludedSequence,
                       inclusionCount, inclusionRevision,
                       inboxStatusRevision, reservationStatusRevision,
                       feeEscrow, failoverUsed>>
       /\ lastDecision' = Decision("heartbeat", durableVersion,
              durableVersion + 1, headRevision, headRevision + 1,
              inclusionRevision, inclusionRevision, inboxStatusRevision,
              inboxStatusRevision, localToken[node], dbToken,
              CanonicalWriter(node), 0, AnyExecutedPending)

RejectNoMutation(node, outcome, index) ==
    /\ LocalWriter(node)
    /\ outcome \in RejectOutcomes
    /\ index \in 0..3
    /\ UNCHANGED <<leaseVars, localVars, durableVars, failoverUsed>>
    /\ lastDecision' = Decision(outcome, durableVersion, durableVersion,
           headRevision, headRevision, inclusionRevision, inclusionRevision,
           inboxStatusRevision, inboxStatusRevision, localToken[node],
           dbToken, CanonicalWriter(node), index, AnyExecutedPending)

RejectStaleFence(node) ==
    /\ StaleLocalWriter(node)
    /\ RejectNoMutation(node, "stale_fence", 0)

RetryCommitted(node, index) ==
    /\ index \in TransferIndices
    /\ TxAt(index) \in IncludedTxIds
    /\ RejectNoMutation(node, "idempotent_retry", index)

RejectConflict(node, index) ==
    /\ index \in TransferIndices
    /\ ~CommittedInclusionGuard(index)
    /\ RejectNoMutation(node, "state_conflict", index)

AcquireAny == \E node \in Nodes : Acquire(node)
ReleaseAny == \E node \in Nodes : Release(node)
ObserveAny == \E node \in Nodes : ObserveLease(node)
PauseAny == \E node \in Nodes : Pause(node)
ResumeAny == \E node \in Nodes : Resume(node)
RestartAny == \E node \in Nodes : Restart(node)
IncludeAny ==
    \E node \in Nodes, index \in TransferIndices : IncludeTransfer(node, index)
HeartbeatAny == \E node \in Nodes : AppendHeartbeat(node)
RejectStaleAny == \E node \in Nodes : RejectStaleFence(node)
RetryAny ==
    \E node \in Nodes, index \in TransferIndices : RetryCommitted(node, index)
RejectConflictAny ==
    \E node \in Nodes, index \in TransferIndices : RejectConflict(node, index)

Next ==
    \/ AcquireAny
    \/ ReleaseAny
    \/ ExpireLease
    \/ ObserveAny
    \/ PauseAny
    \/ ResumeAny
    \/ RestartAny
    \/ FailoverLeaderOne
    \/ IncludeAny
    \/ HeartbeatAny
    \/ RejectStaleAny
    \/ RetryAny
    \/ RejectConflictAny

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
    /\ inboxStatus \in [TransferIndices -> EntryStatuses]
    /\ reservationStatus \in [TransferIndices -> ReservationStatuses]
    /\ blocks \in Seq(BlockType)
    /\ Len(blocks) <= MaxBlocks
    /\ appendReceipts \in Seq(AppendReceiptType)
    /\ Len(appendReceipts) <= MaxBlocks
    /\ inclusionReceipts \in Seq(InclusionReceiptType)
    /\ Len(inclusionReceipts) <= 3
    /\ headHeight \in 0..MaxBlocks
    /\ headHash \in 0..MaxBlocks
    /\ l2Sequence \in 0..MaxBlocks
    /\ headRevision \in 0..MaxBlocks
    /\ lastIncludedSequence \in 0..3
    /\ inclusionCount \in 0..3
    /\ inclusionRevision \in 0..3
    /\ inboxStatusRevision \in 0..3
    /\ reservationStatusRevision \in 0..3
    /\ feeEscrow = InitialFeeEscrow
    /\ durableVersion \in 0..MaxBlocks
    /\ proofDepth \in 0..MaxProofDepth
    /\ failoverUsed \in BOOLEAN
    /\ lastDecision \in DecisionType

SingleAuthoritativeWriter ==
    Cardinality({node \in Nodes : CanonicalWriter(node)}) <= 1

CanonicalHeadContiguous ==
    /\ headHeight = Len(blocks)
    /\ headHash = headHeight
    /\ l2Sequence = headHeight
    /\ headRevision = Len(blocks)
    /\ \A index \in BlockIndices :
        /\ blocks[index].height = index
        /\ blocks[index].hash = index
        /\ blocks[index].parentHash = index - 1
        /\ blocks[index].l2Sequence = index

UniqueBlockHeights ==
    \A left, right \in BlockIndices :
        left # right => blocks[left].height # blocks[right].height

AppendReceiptChainConsistent ==
    /\ Len(appendReceipts) = Len(blocks)
    /\ \A index \in AppendReceiptIndices :
        LET receipt == appendReceipts[index]
            block == blocks[index]
        IN /\ receipt.blockHeight = block.height
           /\ receipt.blockHash = block.hash
           /\ receipt.parentHash = block.parentHash
           /\ receipt.l2Sequence = block.l2Sequence
           /\ receipt.previousReceipt = index - 1
           /\ receipt.fencingToken = block.fencingToken
           /\ receipt.producerNode = block.producerNode
           /\ receipt.producerBoot = block.producerBoot

InclusionIsFIFO ==
    /\ lastIncludedSequence = inclusionCount
    /\ \A index \in TransferIndices :
        IF index <= inclusionCount
        THEN /\ inboxStatus[index] = "included_pending_settlement"
             /\ reservationStatus[index] = "included_fee_escrowed"
        ELSE /\ inboxStatus[index] = "executed_pending_block"
             /\ reservationStatus[index] = "executed_fee_escrowed"
    /\ \A index \in InclusionReceiptIndices :
        inclusionReceipts[index].receiptSequence = index
        /\ inclusionReceipts[index].admissionSequence = index
        /\ inclusionReceipts[index].transactionId = TxAt(index)

InclusionAtMostOnce ==
    \A left, right \in InclusionReceiptIndices :
        left # right =>
            inclusionReceipts[left].transactionId #
                inclusionReceipts[right].transactionId

OneBlockPerExecutedTransfer ==
    /\ Cardinality(TransferBlockIndices) = Len(inclusionReceipts)
    /\ \A index \in InclusionReceiptIndices :
        LET receipt == inclusionReceipts[index]
            block == blocks[receipt.blockHeight]
        IN /\ block.kind = "transfer"
           /\ block.admissionSequence = receipt.admissionSequence
           /\ block.transactionId = receipt.transactionId
           /\ block.hash = receipt.blockHash
           /\ block.parentHash = receipt.parentHash
           /\ block.l2Sequence = receipt.l2Sequence
           /\ receipt.executionReceipt = receipt.admissionSequence
           /\ receipt.previousReceipt = index - 1
           /\ receipt.fee = FeeAt(receipt.admissionSequence)
    /\ \A blockIndex \in TransferBlockIndices :
        \E receiptIndex \in InclusionReceiptIndices :
            inclusionReceipts[receiptIndex].blockHeight = blockIndex

AtomicStatusHeadReceiptUpdates ==
    /\ inclusionRevision = Len(inclusionReceipts)
    /\ inclusionCount = Len(inclusionReceipts)
    /\ inboxStatusRevision = inclusionCount
    /\ reservationStatusRevision = inclusionCount
    /\ durableVersion = Len(blocks)
    /\ lastDecision.outcome = "include" =>
        /\ lastDecision.durableAfter = lastDecision.durableBefore + 1
        /\ lastDecision.headAfter = lastDecision.headBefore + 1
        /\ lastDecision.receiptAfter = lastDecision.receiptBefore + 1
        /\ lastDecision.statusAfter = lastDecision.statusBefore + 1
    /\ lastDecision.outcome = "heartbeat" =>
        /\ lastDecision.durableAfter = lastDecision.durableBefore + 1
        /\ lastDecision.headAfter = lastDecision.headBefore + 1
        /\ lastDecision.receiptAfter = lastDecision.receiptBefore
        /\ lastDecision.statusAfter = lastDecision.statusBefore

FeeEscrowUnchanged ==
    /\ feeEscrow = InitialFeeEscrow
    /\ \A index \in InclusionReceiptIndices :
        inclusionReceipts[index].fee = FeeAt(
            inclusionReceipts[index].admissionSequence)

HeartbeatInclusionMutualExclusion ==
    /\ (lastDecision.outcome = "heartbeat" => ~lastDecision.pendingBefore)
    /\ (lastDecision.outcome = "include" => lastDecision.pendingBefore)
    /\ \A index \in BlockIndices :
        IF blocks[index].kind = "heartbeat"
        THEN /\ blocks[index].admissionSequence = 0
             /\ blocks[index].transactionId = NoTx
        ELSE /\ blocks[index].admissionSequence \in TransferIndices
             /\ blocks[index].transactionId =
                    TxAt(blocks[index].admissionSequence)

OnlyCurrentFenceMayMutate ==
    lastDecision.outcome \in MutationOutcomes =>
        /\ lastDecision.canonicalActive
        /\ lastDecision.writerToken = lastDecision.canonicalToken

RejectsDoNotMutate ==
    lastDecision.outcome \in RejectOutcomes =>
        /\ lastDecision.durableBefore = lastDecision.durableAfter
        /\ lastDecision.headBefore = lastDecision.headAfter
        /\ lastDecision.receiptBefore = lastDecision.receiptAfter
        /\ lastDecision.statusBefore = lastDecision.statusAfter

CrashRestartFailoverPreserveDurableState ==
    lastDecision.outcome \in ControlOutcomes =>
        /\ lastDecision.durableBefore = lastDecision.durableAfter
        /\ lastDecision.headBefore = lastDecision.headAfter
        /\ lastDecision.receiptBefore = lastDecision.receiptAfter
        /\ lastDecision.statusBefore = lastDecision.statusAfter

FencingTokensMonotonic ==
    /\ \A index \in 2..Len(appendReceipts) :
        appendReceipts[index - 1].fencingToken <=
            appendReceipts[index].fencingToken
    /\ \A index \in 2..Len(inclusionReceipts) :
        inclusionReceipts[index - 1].fencingToken <=
            inclusionReceipts[index].fencingToken

SenderCoverage ==
    {SenderAt(index) : index \in TransferIndices} = Senders

SafetyInvariant ==
    /\ TypeOK
    /\ SingleAuthoritativeWriter
    /\ CanonicalHeadContiguous
    /\ UniqueBlockHeights
    /\ AppendReceiptChainConsistent
    /\ InclusionIsFIFO
    /\ InclusionAtMostOnce
    /\ OneBlockPerExecutedTransfer
    /\ AtomicStatusHeadReceiptUpdates
    /\ FeeEscrowUnchanged
    /\ HeartbeatInclusionMutualExclusion
    /\ OnlyCurrentFenceMayMutate
    /\ RejectsDoNotMutate
    /\ CrashRestartFailoverPreserveDurableState
    /\ FencingTokensMonotonic
    /\ SenderCoverage

LeaderOne ==
    /\ dbHolder = N1
    /\ dbToken = 1
    /\ leaseActive = TRUE
    /\ nodeUp = AllNodesUp
    /\ bootEpoch = ZeroBoots
    /\ localBelievesLeader = LeaderMap(N1)
    /\ localBoot = ZeroBoots
    /\ localToken = TokenMap(N1, 1)
    /\ failoverUsed = FALSE

LeaderTwoAfterTakeover ==
    /\ dbHolder = N2
    /\ dbToken = 2
    /\ leaseActive = TRUE
    /\ nodeUp = AllNodesUp
    /\ bootEpoch = ZeroBoots
    /\ localBelievesLeader = DualLeaderMap
    /\ localBoot = ZeroBoots
    /\ localToken = TakeoverTokens
    /\ failoverUsed = TRUE

IncludedEntries(count) ==
    [index \in TransferIndices |->
        IF index <= count
        THEN "included_pending_settlement"
        ELSE "executed_pending_block"]

IncludedReservations(count) ==
    [index \in TransferIndices |->
        IF index <= count
        THEN "included_fee_escrowed"
        ELSE "executed_fee_escrowed"]

B1 == TransferBlock(1, 1, 1, N1, 0)
B2 == TransferBlock(2, 2, 2, N2, 0)
B3 == TransferBlock(3, 3, 2, N2, 0)
H4 == HeartbeatBlock(4, 2, N2, 0)
AR1 == AppendReceipt(B1, 0)
AR2 == AppendReceipt(B2, 1)
AR3 == AppendReceipt(B3, 2)
AR4 == AppendReceipt(H4, 3)
IR1 == InclusionReceipt(1, 1, B1, 0)
IR2 == InclusionReceipt(2, 2, B2, 1)
IR3 == InclusionReceipt(3, 3, B3, 2)

AuthorityState(count, blockSequence, appendSequence, inclusionSequence) ==
    /\ inboxStatus = IncludedEntries(count)
    /\ reservationStatus = IncludedReservations(count)
    /\ blocks = blockSequence
    /\ appendReceipts = appendSequence
    /\ inclusionReceipts = inclusionSequence
    /\ headHeight = Len(blockSequence)
    /\ headHash = Len(blockSequence)
    /\ l2Sequence = Len(blockSequence)
    /\ headRevision = Len(blockSequence)
    /\ lastIncludedSequence = count
    /\ inclusionCount = count
    /\ inclusionRevision = count
    /\ inboxStatusRevision = count
    /\ reservationStatusRevision = count
    /\ feeEscrow = InitialFeeEscrow
    /\ durableVersion = Len(blockSequence)

Harness(decision) ==
    /\ proofDepth = 0
    /\ lastDecision = decision

LeaderOneEmptyHarness ==
    /\ LeaderOne
    /\ AuthorityState(0, << >>, << >>, << >>)
    /\ Harness(Decision("acquire", 0, 0, 0, 0, 0, 0, 0, 0,
                        1, 1, TRUE, 0, TRUE))

LeaderOneIncludedHarness ==
    /\ LeaderOne
    /\ AuthorityState(1, <<B1>>, <<AR1>>, <<IR1>>)
    /\ Harness(Decision("include", 0, 1, 0, 1, 0, 1, 0, 1,
                        1, 1, TRUE, 1, TRUE))

TakeoverIncludedHarness ==
    /\ LeaderTwoAfterTakeover
    /\ AuthorityState(2, <<B1, B2>>, <<AR1, AR2>>, <<IR1, IR2>>)
    /\ Harness(Decision("include", 1, 2, 1, 2, 1, 2, 1, 2,
                        2, 2, TRUE, 2, TRUE))

CompleteHeartbeatHarness ==
    /\ LeaderTwoAfterTakeover
    /\ AuthorityState(
           3, <<B1, B2, B3, H4>>, <<AR1, AR2, AR3, AR4>>,
           <<IR1, IR2, IR3>>)
    /\ Harness(Decision("heartbeat", 3, 4, 3, 4, 3, 3, 3, 3,
                        2, 2, TRUE, 0, FALSE))

ConsecutionInit ==
    Init \/ LeaderOneEmptyHarness \/ LeaderOneIncludedHarness \/
    TakeoverIncludedHarness \/ CompleteHeartbeatHarness

LivenessInit == LeaderOneEmptyHarness

LivenessInclude == IncludeAny /\ UNCHANGED proofDepth
LivenessFailover == FailoverLeaderOne /\ UNCHANGED proofDepth
LivenessAcquire == Acquire(N2) /\ UNCHANGED proofDepth

LivenessNext ==
    \/ LivenessInclude
    \/ LivenessFailover
    \/ LivenessAcquire

LivenessSpec ==
    /\ LivenessInit
    /\ [][LivenessNext]_vars
    /\ WF_vars(LivenessInclude)
    /\ WF_vars(LivenessAcquire)

EventualInclusion == <>(inclusionCount = 3)

=============================================================================
