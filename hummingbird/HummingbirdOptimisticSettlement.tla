------------------- MODULE HummingbirdOptimisticSettlement -------------------
\* Bounded transition model for V13 Hummingbird-to-Peregrine settlement.
\*
\* Root admission models HTTP 200/202 only. CanonicalRootInclusion models the
\* durable V11 Peregrine inclusion receipt. Witness and receipt identifiers
\* abstract collision-free domain-separated BLAKE3 values; authenticated input
\* abstracts ML-DSA verification. This model does not prove Java, SQL,
\* PostgreSQL, BLAKE3, ML-DSA, scheduler, or network implementation behavior.

EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS
    Nodes,
    SettlementIds,
    NoNode,
    NoSettlement,
    N1,
    N2,
    S1,
    S2,
    MaxToken,
    MaxBootEpoch,
    MaxProofDepth,
    EnableAdmissionFinalityMutant

ASSUME /\ Nodes = {N1, N2}
       /\ SettlementIds = {S1, S2}
       /\ N1 # N2
       /\ S1 # S2
       /\ NoNode \notin Nodes
       /\ NoSettlement \notin SettlementIds
       /\ Nodes \cap SettlementIds = {}
       /\ MaxToken >= 2
       /\ MaxBootEpoch >= 1
       /\ MaxProofDepth >= 1
       /\ EnableAdmissionFinalityMutant \in BOOLEAN

SettlementIndices == 1..2
FeePerSettlement == 4
InitialFeeTotal == 2 * FeePerSettlement
MaxDurableVersion == 20
MaxChallengeReceipts == 4

SettlementAt(index) == IF index = 1 THEN S1 ELSE S2
IndexOf(settlement) == IF settlement = S1 THEN 1 ELSE 2
HighCapacity(settlement) == settlement = S2

HummingbirdStages == {
    "included_pending_settlement",
    "witness_published",
    "root_admitted",
    "settled_pending_challenge",
    "challenged",
    "finalized"
}

PeregrineStages == {
    "unknown",
    "admitted",
    "included",
    "pending_challenge",
    "challenged",
    "finalized"
}

HummingbirdMutationOutcomes == {"publish", "submit_root", "release_fee"}
PeregrineMutationOutcomes == {
    "include_root", "replay", "deadline", "invalid_challenge",
    "corrupt_witness", "valid_challenge", "finalize"
}
MutationOutcomes == HummingbirdMutationOutcomes \union PeregrineMutationOutcomes
ControlOutcomes == {
    "none", "acquire", "release", "expire", "observe", "pause", "resume",
    "restart", "failover"
}
RejectOutcomes == {
    "stale_fence", "duplicate_admission", "duplicate_finalization",
    "duplicate_release"
}
DecisionOutcomes == MutationOutcomes \union ControlOutcomes \union RejectOutcomes

WitnessReceiptType == [
    sequence : SettlementIndices,
    settlementId : SettlementIds,
    previousCheckpoint : 0..2,
    previousReceipt : 0..2
]

InclusionReceiptType == [
    sequence : SettlementIndices,
    settlementId : SettlementIds,
    previousReceipt : 0..2
]

ChallengeReceiptType == [
    sequence : 1..MaxChallengeReceipts,
    settlementId : SettlementIds,
    valid : BOOLEAN,
    previousReceipt : 0..MaxChallengeReceipts
]

FinalizationReceiptType == [
    sequence : SettlementIndices,
    settlementId : SettlementIds,
    previousReceipt : 0..2
]

FeeReleaseReceiptType == [
    sequence : SettlementIndices,
    settlementId : SettlementIds,
    fee : 1..FeePerSettlement,
    previousReceipt : 0..2,
    fencingToken : 1..MaxToken,
    producerNode : Nodes,
    producerBoot : 0..MaxBootEpoch
]

DecisionType == [
    outcome : DecisionOutcomes,
    durableBefore : 0..MaxDurableVersion,
    durableAfter : 0..MaxDurableVersion,
    witnessBefore : 0..2,
    witnessAfter : 0..2,
    inclusionBefore : 0..2,
    inclusionAfter : 0..2,
    challengeBefore : 0..MaxChallengeReceipts,
    challengeAfter : 0..MaxChallengeReceipts,
    finalizationBefore : 0..2,
    finalizationAfter : 0..2,
    releaseBefore : 0..2,
    releaseAfter : 0..2,
    writerToken : 0..MaxToken,
    canonicalToken : 0..MaxToken,
    canonicalActive : BOOLEAN,
    settlementId : SettlementIds \union {NoSettlement}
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
    hummingbirdStage,
    peregrineStage,
    witnessPublished,
    witnessValid,
    rootAdmitted,
    rootIncluded,
    replayValid,
    deadlinePassed,
    validChallenge,
    settlementFinalized,
    feeReleased,
    witnessReceipts,
    inclusionReceipts,
    challengeReceipts,
    finalizationReceipts,
    feeReleaseReceipts,
    feeEscrow,
    finalizedFees,
    bridgeBurned,
    bridgeTreasury,
    bridgeValidator,
    publishedCount,
    durableVersion,
    proofDepth,
    failoverUsed,
    lastDecision

leaseVars == <<dbHolder, dbToken, leaseActive>>
localVars == <<nodeUp, bootEpoch, localBelievesLeader, localBoot, localToken>>
stageVars == <<hummingbirdStage, peregrineStage>>
evidenceVars == <<witnessPublished, witnessValid, rootAdmitted, rootIncluded,
                  replayValid, deadlinePassed, validChallenge,
                  settlementFinalized, feeReleased>>
receiptVars == <<witnessReceipts, inclusionReceipts, challengeReceipts,
                 finalizationReceipts, feeReleaseReceipts>>
accountingVars == <<feeEscrow, finalizedFees, bridgeBurned, bridgeTreasury,
                    bridgeValidator>>
durableVars == <<stageVars, evidenceVars, receiptVars, accountingVars,
                 publishedCount, durableVersion>>
vars == <<leaseVars, localVars, durableVars, proofDepth, failoverUsed,
          lastDecision>>

Decision(outcome, durableBefore, durableAfter, witnessBefore, witnessAfter,
         inclusionBefore, inclusionAfter, challengeBefore, challengeAfter,
         finalizationBefore, finalizationAfter, releaseBefore, releaseAfter,
         writerToken, canonicalToken, canonicalActive, settlementId) ==
    [outcome |-> outcome,
     durableBefore |-> durableBefore,
     durableAfter |-> durableAfter,
     witnessBefore |-> witnessBefore,
     witnessAfter |-> witnessAfter,
     inclusionBefore |-> inclusionBefore,
     inclusionAfter |-> inclusionAfter,
     challengeBefore |-> challengeBefore,
     challengeAfter |-> challengeAfter,
     finalizationBefore |-> finalizationBefore,
     finalizationAfter |-> finalizationAfter,
     releaseBefore |-> releaseBefore,
     releaseAfter |-> releaseAfter,
     writerToken |-> writerToken,
     canonicalToken |-> canonicalToken,
     canonicalActive |-> canonicalActive,
     settlementId |-> settlementId]

NoOpDecision == Decision("none", 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                         0, 0, FALSE, NoSettlement)

AllNodesUp == [node \in Nodes |-> TRUE]
ZeroBoots == [node \in Nodes |-> 0]
NoLeaders == [node \in Nodes |-> FALSE]
ZeroTokens == [node \in Nodes |-> 0]
LeaderMap(node) == [candidate \in Nodes |-> candidate = node]
TokenMap(node, token) ==
    [candidate \in Nodes |-> IF candidate = node THEN token ELSE 0]
DualLeaderMap == [node \in Nodes |-> TRUE]
TakeoverTokens == [node \in Nodes |-> IF node = N1 THEN 1 ELSE 2]

BoolMap(first, second) ==
    [settlement \in SettlementIds |-> IF settlement = S1 THEN first ELSE second]

StageMap(first, second) ==
    [settlement \in SettlementIds |-> IF settlement = S1 THEN first ELSE second]

EscrowMap(first, second) ==
    [settlement \in SettlementIds |-> IF settlement = S1 THEN first ELSE second]

InitialHummingbirdStages ==
    [settlement \in SettlementIds |-> "included_pending_settlement"]
InitialPeregrineStages == [settlement \in SettlementIds |-> "unknown"]
AllFalse == [settlement \in SettlementIds |-> FALSE]
InitialEscrow == [settlement \in SettlementIds |-> FeePerSettlement]

WitnessReceipt(sequence, settlement, previousCheckpoint, previousReceipt) ==
    [sequence |-> sequence,
     settlementId |-> settlement,
     previousCheckpoint |-> previousCheckpoint,
     previousReceipt |-> previousReceipt]

InclusionReceipt(sequence, settlement, previousReceipt) ==
    [sequence |-> sequence,
     settlementId |-> settlement,
     previousReceipt |-> previousReceipt]

ChallengeReceipt(sequence, settlement, valid, previousReceipt) ==
    [sequence |-> sequence,
     settlementId |-> settlement,
     valid |-> valid,
     previousReceipt |-> previousReceipt]

FinalizationReceipt(sequence, settlement, previousReceipt) ==
    [sequence |-> sequence,
     settlementId |-> settlement,
     previousReceipt |-> previousReceipt]

FeeReleaseReceipt(sequence, settlement, previousReceipt, token, node, boot) ==
    [sequence |-> sequence,
     settlementId |-> settlement,
     fee |-> FeePerSettlement,
     previousReceipt |-> previousReceipt,
     fencingToken |-> token,
     producerNode |-> node,
     producerBoot |-> boot]

WitnessReceiptIndices == 1..Len(witnessReceipts)
InclusionReceiptIndices == 1..Len(inclusionReceipts)
ChallengeReceiptIndices == 1..Len(challengeReceipts)
FinalizationReceiptIndices == 1..Len(finalizationReceipts)
FeeReleaseReceiptIndices == 1..Len(feeReleaseReceipts)

FinalizedSettlements ==
    {settlement \in SettlementIds : settlementFinalized[settlement]}
ReleasedSettlements ==
    {settlement \in SettlementIds : feeReleased[settlement]}
IncludedSettlements ==
    {settlement \in SettlementIds : rootIncluded[settlement]}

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

CanonicalRootReady(settlement) ==
    rootIncluded[settlement] \/
        (EnableAdmissionFinalityMutant /\ rootAdmitted[settlement])

CanPublish(settlement) ==
    /\ IndexOf(settlement) = publishedCount + 1
    /\ (IndexOf(settlement) = 1 \/
        settlementFinalized[SettlementAt(IndexOf(settlement) - 1)])

SnapshotDecision(outcome, settlement, writerToken, active) ==
    Decision(outcome, durableVersion, durableVersion,
             Len(witnessReceipts), Len(witnessReceipts),
             Len(inclusionReceipts), Len(inclusionReceipts),
             Len(challengeReceipts), Len(challengeReceipts),
             Len(finalizationReceipts), Len(finalizationReceipts),
             Len(feeReleaseReceipts), Len(feeReleaseReceipts),
             writerToken, dbToken, active, settlement)

MutationDecision(outcome, settlement, writerToken, active,
                 witnessDelta, inclusionDelta, challengeDelta,
                 finalizationDelta, releaseDelta) ==
    Decision(outcome, durableVersion, durableVersion + 1,
             Len(witnessReceipts), Len(witnessReceipts) + witnessDelta,
             Len(inclusionReceipts), Len(inclusionReceipts) + inclusionDelta,
             Len(challengeReceipts), Len(challengeReceipts) + challengeDelta,
             Len(finalizationReceipts),
             Len(finalizationReceipts) + finalizationDelta,
             Len(feeReleaseReceipts), Len(feeReleaseReceipts) + releaseDelta,
             writerToken, dbToken, active, settlement)

Init ==
    /\ dbHolder = NoNode
    /\ dbToken = 0
    /\ leaseActive = FALSE
    /\ nodeUp = AllNodesUp
    /\ bootEpoch = ZeroBoots
    /\ localBelievesLeader = NoLeaders
    /\ localBoot = ZeroBoots
    /\ localToken = ZeroTokens
    /\ hummingbirdStage = InitialHummingbirdStages
    /\ peregrineStage = InitialPeregrineStages
    /\ witnessPublished = AllFalse
    /\ witnessValid = AllFalse
    /\ rootAdmitted = AllFalse
    /\ rootIncluded = AllFalse
    /\ replayValid = AllFalse
    /\ deadlinePassed = AllFalse
    /\ validChallenge = AllFalse
    /\ settlementFinalized = AllFalse
    /\ feeReleased = AllFalse
    /\ witnessReceipts = << >>
    /\ inclusionReceipts = << >>
    /\ challengeReceipts = << >>
    /\ finalizationReceipts = << >>
    /\ feeReleaseReceipts = << >>
    /\ feeEscrow = InitialEscrow
    /\ finalizedFees = 0
    /\ bridgeBurned = 0
    /\ bridgeTreasury = 0
    /\ bridgeValidator = 0
    /\ publishedCount = 0
    /\ durableVersion = 0
    /\ proofDepth = 0
    /\ failoverUsed = FALSE
    /\ lastDecision = NoOpDecision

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
    /\ lastDecision' = SnapshotDecision(
           "acquire", NoSettlement, dbToken + 1, TRUE)

Release(node) ==
    /\ CanonicalWriter(node)
    /\ leaseActive' = FALSE
    /\ localBelievesLeader' = [localBelievesLeader EXCEPT ![node] = FALSE]
    /\ UNCHANGED <<dbHolder, dbToken, nodeUp, bootEpoch, localBoot,
                    localToken, durableVars, failoverUsed>>
    /\ lastDecision' = SnapshotDecision(
           "release", NoSettlement, localToken[node], TRUE)

ExpireLease ==
    /\ leaseActive
    /\ leaseActive' = FALSE
    /\ UNCHANGED <<dbHolder, dbToken, localVars, durableVars, failoverUsed>>
    /\ lastDecision' = SnapshotDecision(
           "expire", NoSettlement, 0, FALSE)

ObserveLease(node) ==
    LET owns == leaseActive /\ dbHolder = node /\ nodeUp[node]
    IN /\ nodeUp[node]
       /\ localBelievesLeader' = [localBelievesLeader EXCEPT ![node] = owns]
       /\ localBoot' = [localBoot EXCEPT ![node] = bootEpoch[node]]
       /\ localToken' = [localToken EXCEPT ![node] = dbToken]
       /\ UNCHANGED <<leaseVars, nodeUp, bootEpoch, durableVars, failoverUsed>>
       /\ lastDecision' = SnapshotDecision(
              "observe", NoSettlement, dbToken, owns)

Pause(node) ==
    /\ nodeUp[node]
    /\ nodeUp' = [nodeUp EXCEPT ![node] = FALSE]
    /\ UNCHANGED <<leaseVars, bootEpoch, localBelievesLeader, localBoot,
                    localToken, durableVars, failoverUsed>>
    /\ lastDecision' = SnapshotDecision(
           "pause", NoSettlement, localToken[node], CanonicalWriter(node))

Resume(node) ==
    /\ ~nodeUp[node]
    /\ nodeUp' = [nodeUp EXCEPT ![node] = TRUE]
    /\ UNCHANGED <<leaseVars, bootEpoch, localBelievesLeader, localBoot,
                    localToken, durableVars, failoverUsed>>
    /\ lastDecision' = SnapshotDecision(
           "resume", NoSettlement, localToken[node], FALSE)

Restart(node) ==
    /\ bootEpoch[node] < MaxBootEpoch
    /\ nodeUp' = [nodeUp EXCEPT ![node] = TRUE]
    /\ bootEpoch' = [bootEpoch EXCEPT ![node] = @ + 1]
    /\ localBelievesLeader' = [localBelievesLeader EXCEPT ![node] = FALSE]
    /\ localBoot' = [localBoot EXCEPT ![node] = bootEpoch[node] + 1]
    /\ localToken' = [localToken EXCEPT ![node] = 0]
    /\ UNCHANGED <<leaseVars, durableVars, failoverUsed>>
    /\ lastDecision' = SnapshotDecision(
           "restart", NoSettlement, 0, FALSE)

FailoverLeaderOne ==
    /\ ~failoverUsed
    /\ CanonicalWriter(N1)
    /\ nodeUp[N2]
    /\ leaseActive' = FALSE
    /\ nodeUp' = [nodeUp EXCEPT ![N1] = FALSE]
    /\ failoverUsed' = TRUE
    /\ UNCHANGED <<dbHolder, dbToken, bootEpoch, localBelievesLeader,
                    localBoot, localToken, durableVars>>
    /\ lastDecision' = SnapshotDecision(
           "failover", NoSettlement, localToken[N1], TRUE)

PublishWitness(node, settlement) ==
    LET receipt == WitnessReceipt(
            Len(witnessReceipts) + 1, settlement, IndexOf(settlement) - 1,
            Len(witnessReceipts))
    IN /\ CanonicalWriter(node)
       /\ CanPublish(settlement)
       /\ ~witnessPublished[settlement]
       /\ witnessPublished' = [witnessPublished EXCEPT ![settlement] = TRUE]
       /\ witnessValid' = [witnessValid EXCEPT ![settlement] = TRUE]
       /\ hummingbirdStage' = [hummingbirdStage EXCEPT
              ![settlement] = "witness_published"]
       /\ witnessReceipts' = Append(witnessReceipts, receipt)
       /\ publishedCount' = publishedCount + 1
       /\ durableVersion' = durableVersion + 1
       /\ UNCHANGED <<leaseVars, localVars, peregrineStage, rootAdmitted,
              rootIncluded, replayValid, deadlinePassed, validChallenge,
              settlementFinalized, feeReleased, inclusionReceipts,
              challengeReceipts, finalizationReceipts, feeReleaseReceipts,
              accountingVars, failoverUsed>>
       /\ lastDecision' = MutationDecision(
              "publish", settlement, localToken[node], CanonicalWriter(node),
              1, 0, 0, 0, 0)

SubmitRoot(node, settlement) ==
    /\ CanonicalWriter(node)
    /\ witnessPublished[settlement]
    /\ witnessValid[settlement]
    /\ ~rootAdmitted[settlement]
    /\ hummingbirdStage[settlement] = "witness_published"
    /\ rootAdmitted' = [rootAdmitted EXCEPT ![settlement] = TRUE]
    /\ hummingbirdStage' = [hummingbirdStage EXCEPT
           ![settlement] = "root_admitted"]
    /\ peregrineStage' = [peregrineStage EXCEPT ![settlement] = "admitted"]
    /\ durableVersion' = durableVersion + 1
    /\ UNCHANGED <<leaseVars, localVars, witnessPublished, witnessValid,
           rootIncluded, replayValid, deadlinePassed, validChallenge,
           settlementFinalized, feeReleased, receiptVars, accountingVars,
           publishedCount, failoverUsed>>
    /\ lastDecision' = MutationDecision(
           "submit_root", settlement, localToken[node], CanonicalWriter(node),
           0, 0, 0, 0, 0)

CanonicalRootInclusion(settlement) ==
    LET receipt == InclusionReceipt(
            Len(inclusionReceipts) + 1, settlement, Len(inclusionReceipts))
    IN /\ rootAdmitted[settlement]
       /\ ~rootIncluded[settlement]
       /\ rootIncluded' = [rootIncluded EXCEPT ![settlement] = TRUE]
       /\ peregrineStage' = [peregrineStage EXCEPT ![settlement] = "included"]
       /\ inclusionReceipts' = Append(inclusionReceipts, receipt)
       /\ durableVersion' = durableVersion + 1
       /\ UNCHANGED <<leaseVars, localVars, hummingbirdStage,
              witnessPublished, witnessValid, rootAdmitted, replayValid,
              deadlinePassed, validChallenge, settlementFinalized, feeReleased,
              witnessReceipts, challengeReceipts, finalizationReceipts,
              feeReleaseReceipts, accountingVars, publishedCount, failoverUsed>>
       /\ lastDecision' = MutationDecision(
              "include_root", settlement, 0, leaseActive,
              0, 1, 0, 0, 0)

ReplayWitness(settlement) ==
    /\ CanonicalRootReady(settlement)
    /\ witnessPublished[settlement]
    /\ witnessValid[settlement]
    /\ ~replayValid[settlement]
    /\ replayValid' = [replayValid EXCEPT ![settlement] = TRUE]
    /\ peregrineStage' = [peregrineStage EXCEPT
           ![settlement] = "pending_challenge"]
    /\ hummingbirdStage' = [hummingbirdStage EXCEPT
           ![settlement] = "settled_pending_challenge"]
    /\ durableVersion' = durableVersion + 1
    /\ UNCHANGED <<leaseVars, localVars, witnessPublished, witnessValid,
           rootAdmitted, rootIncluded, deadlinePassed, validChallenge,
           settlementFinalized, feeReleased, receiptVars, accountingVars,
           publishedCount, failoverUsed>>
    /\ lastDecision' = MutationDecision(
           "replay", settlement, 0, leaseActive, 0, 0, 0, 0, 0)

AdvanceDeadline(settlement) ==
    /\ peregrineStage[settlement] = "pending_challenge"
    /\ replayValid[settlement]
    /\ ~deadlinePassed[settlement]
    /\ ~validChallenge[settlement]
    /\ deadlinePassed' = [deadlinePassed EXCEPT ![settlement] = TRUE]
    /\ durableVersion' = durableVersion + 1
    /\ UNCHANGED <<leaseVars, localVars, stageVars, witnessPublished,
           witnessValid, rootAdmitted, rootIncluded, replayValid,
           validChallenge, settlementFinalized, feeReleased, receiptVars,
           accountingVars, publishedCount, failoverUsed>>
    /\ lastDecision' = MutationDecision(
           "deadline", settlement, 0, leaseActive, 0, 0, 0, 0, 0)

InvalidChallenge(settlement) ==
    LET alreadyRecorded ==
            \E index \in ChallengeReceiptIndices :
                challengeReceipts[index].settlementId = settlement /\
                    ~challengeReceipts[index].valid
        receipt == ChallengeReceipt(
            Len(challengeReceipts) + 1, settlement, FALSE,
            Len(challengeReceipts))
    IN /\ peregrineStage[settlement] = "pending_challenge"
       /\ ~alreadyRecorded
       /\ Len(challengeReceipts) < MaxChallengeReceipts
       /\ challengeReceipts' = Append(challengeReceipts, receipt)
       /\ durableVersion' = durableVersion + 1
       /\ UNCHANGED <<leaseVars, localVars, stageVars, evidenceVars,
              witnessReceipts, inclusionReceipts, finalizationReceipts,
              feeReleaseReceipts, accountingVars, publishedCount, failoverUsed>>
       /\ lastDecision' = MutationDecision(
              "invalid_challenge", settlement, 0, leaseActive,
              0, 0, 1, 0, 0)

CorruptWitness(settlement) ==
    /\ peregrineStage[settlement] = "pending_challenge"
    /\ witnessValid[settlement]
    /\ ~settlementFinalized[settlement]
    /\ witnessValid' = [witnessValid EXCEPT ![settlement] = FALSE]
    /\ durableVersion' = durableVersion + 1
    /\ UNCHANGED <<leaseVars, localVars, stageVars, witnessPublished,
           rootAdmitted, rootIncluded, replayValid, deadlinePassed,
           validChallenge, settlementFinalized, feeReleased, receiptVars,
           accountingVars, publishedCount, failoverUsed>>
    /\ lastDecision' = MutationDecision(
           "corrupt_witness", settlement, 0, leaseActive,
           0, 0, 0, 0, 0)

ValidChallenge(settlement) ==
    LET receipt == ChallengeReceipt(
            Len(challengeReceipts) + 1, settlement, TRUE,
            Len(challengeReceipts))
    IN /\ peregrineStage[settlement] = "pending_challenge"
       /\ ~witnessValid[settlement]
       /\ ~validChallenge[settlement]
       /\ ~settlementFinalized[settlement]
       /\ Len(challengeReceipts) < MaxChallengeReceipts
       /\ validChallenge' = [validChallenge EXCEPT ![settlement] = TRUE]
       /\ peregrineStage' = [peregrineStage EXCEPT
              ![settlement] = "challenged"]
       /\ hummingbirdStage' = [hummingbirdStage EXCEPT
              ![settlement] = "challenged"]
       /\ challengeReceipts' = Append(challengeReceipts, receipt)
       /\ durableVersion' = durableVersion + 1
       /\ UNCHANGED <<leaseVars, localVars, witnessPublished, witnessValid,
              rootAdmitted, rootIncluded, replayValid, deadlinePassed,
              settlementFinalized, feeReleased, witnessReceipts,
              inclusionReceipts, finalizationReceipts, feeReleaseReceipts,
              accountingVars, publishedCount, failoverUsed>>
       /\ lastDecision' = MutationDecision(
              "valid_challenge", settlement, 0, leaseActive,
              0, 0, 1, 0, 0)

FinalizeSettlement(settlement) ==
    LET receipt == FinalizationReceipt(
            Len(finalizationReceipts) + 1, settlement,
            Len(finalizationReceipts))
    IN /\ peregrineStage[settlement] = "pending_challenge"
       /\ CanonicalRootReady(settlement)
       /\ replayValid[settlement]
       /\ witnessValid[settlement]
       /\ deadlinePassed[settlement]
       /\ ~validChallenge[settlement]
       /\ ~settlementFinalized[settlement]
       /\ settlementFinalized' = [settlementFinalized EXCEPT
              ![settlement] = TRUE]
       /\ peregrineStage' = [peregrineStage EXCEPT
              ![settlement] = "finalized"]
       /\ finalizationReceipts' = Append(finalizationReceipts, receipt)
       /\ bridgeBurned' = bridgeBurned +
              (IF HighCapacity(settlement) THEN 2 ELSE 0)
       /\ bridgeTreasury' = bridgeTreasury +
              (IF HighCapacity(settlement) THEN 1 ELSE 0)
       /\ bridgeValidator' = bridgeValidator +
              (IF HighCapacity(settlement) THEN 1 ELSE FeePerSettlement)
       /\ durableVersion' = durableVersion + 1
       /\ UNCHANGED <<leaseVars, localVars, hummingbirdStage,
              witnessPublished, witnessValid, rootAdmitted, rootIncluded,
              replayValid, deadlinePassed, validChallenge, feeReleased,
              witnessReceipts, inclusionReceipts, challengeReceipts,
              feeReleaseReceipts, feeEscrow, finalizedFees, publishedCount,
              failoverUsed>>
       /\ lastDecision' = MutationDecision(
              "finalize", settlement, 0, leaseActive, 0, 0, 0, 1, 0)

ReleaseFee(node, settlement) ==
    LET receipt == FeeReleaseReceipt(
            Len(feeReleaseReceipts) + 1, settlement,
            Len(feeReleaseReceipts), localToken[node], node, bootEpoch[node])
    IN /\ CanonicalWriter(node)
       /\ settlementFinalized[settlement]
       /\ ~validChallenge[settlement]
       /\ ~feeReleased[settlement]
       /\ feeEscrow[settlement] = FeePerSettlement
       /\ feeReleased' = [feeReleased EXCEPT ![settlement] = TRUE]
       /\ hummingbirdStage' = [hummingbirdStage EXCEPT
              ![settlement] = "finalized"]
       /\ feeEscrow' = [feeEscrow EXCEPT ![settlement] = 0]
       /\ finalizedFees' = finalizedFees + FeePerSettlement
       /\ feeReleaseReceipts' = Append(feeReleaseReceipts, receipt)
       /\ durableVersion' = durableVersion + 1
       /\ UNCHANGED <<leaseVars, localVars, peregrineStage,
              witnessPublished, witnessValid, rootAdmitted, rootIncluded,
              replayValid, deadlinePassed, validChallenge,
              settlementFinalized, witnessReceipts, inclusionReceipts,
              challengeReceipts, finalizationReceipts, bridgeBurned,
              bridgeTreasury, bridgeValidator, publishedCount, failoverUsed>>
       /\ lastDecision' = MutationDecision(
              "release_fee", settlement, localToken[node], CanonicalWriter(node),
              0, 0, 0, 0, 1)

RejectStaleFence(node, settlement) ==
    /\ StaleLocalWriter(node)
    /\ settlement \in SettlementIds
    /\ UNCHANGED <<leaseVars, localVars, durableVars, failoverUsed>>
    /\ lastDecision' = SnapshotDecision(
           "stale_fence", settlement, localToken[node], FALSE)

RetryAdmission(node, settlement) ==
    /\ CanonicalWriter(node)
    /\ rootAdmitted[settlement]
    /\ UNCHANGED <<leaseVars, localVars, durableVars, failoverUsed>>
    /\ lastDecision' = SnapshotDecision(
           "duplicate_admission", settlement, localToken[node], TRUE)

RetryFinalization(settlement) ==
    /\ settlementFinalized[settlement]
    /\ UNCHANGED <<leaseVars, localVars, durableVars, failoverUsed>>
    /\ lastDecision' = SnapshotDecision(
           "duplicate_finalization", settlement, 0, leaseActive)

RetryFeeRelease(node, settlement) ==
    /\ CanonicalWriter(node)
    /\ feeReleased[settlement]
    /\ UNCHANGED <<leaseVars, localVars, durableVars, failoverUsed>>
    /\ lastDecision' = SnapshotDecision(
           "duplicate_release", settlement, localToken[node], TRUE)

AcquireAny == \E node \in Nodes : Acquire(node)
ReleaseAny == \E node \in Nodes : Release(node)
ObserveAny == \E node \in Nodes : ObserveLease(node)
PauseAny == \E node \in Nodes : Pause(node)
ResumeAny == \E node \in Nodes : Resume(node)
RestartAny == \E node \in Nodes : Restart(node)
PublishAny ==
    \E node \in Nodes, settlement \in SettlementIds :
        PublishWitness(node, settlement)
SubmitAny ==
    \E node \in Nodes, settlement \in SettlementIds : SubmitRoot(node, settlement)
IncludeAny == \E settlement \in SettlementIds : CanonicalRootInclusion(settlement)
ReplayAny == \E settlement \in SettlementIds : ReplayWitness(settlement)
DeadlineAny == \E settlement \in SettlementIds : AdvanceDeadline(settlement)
InvalidChallengeAny ==
    \E settlement \in SettlementIds : InvalidChallenge(settlement)
CorruptAny == \E settlement \in SettlementIds : CorruptWitness(settlement)
ValidChallengeAny == \E settlement \in SettlementIds : ValidChallenge(settlement)
FinalizeAny == \E settlement \in SettlementIds : FinalizeSettlement(settlement)
ReleaseFeeAny ==
    \E node \in Nodes, settlement \in SettlementIds : ReleaseFee(node, settlement)
RejectStaleAny ==
    \E node \in Nodes, settlement \in SettlementIds :
        RejectStaleFence(node, settlement)
RetryAdmissionAny ==
    \E node \in Nodes, settlement \in SettlementIds :
        RetryAdmission(node, settlement)
RetryFinalizationAny ==
    \E settlement \in SettlementIds : RetryFinalization(settlement)
RetryFeeReleaseAny ==
    \E node \in Nodes, settlement \in SettlementIds :
        RetryFeeRelease(node, settlement)

Next ==
    \/ AcquireAny
    \/ ReleaseAny
    \/ ExpireLease
    \/ ObserveAny
    \/ PauseAny
    \/ ResumeAny
    \/ RestartAny
    \/ FailoverLeaderOne
    \/ PublishAny
    \/ SubmitAny
    \/ IncludeAny
    \/ ReplayAny
    \/ DeadlineAny
    \/ InvalidChallengeAny
    \/ CorruptAny
    \/ ValidChallengeAny
    \/ FinalizeAny
    \/ ReleaseFeeAny
    \/ RejectStaleAny
    \/ RetryAdmissionAny
    \/ RetryFinalizationAny
    \/ RetryFeeReleaseAny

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
    /\ hummingbirdStage \in [SettlementIds -> HummingbirdStages]
    /\ peregrineStage \in [SettlementIds -> PeregrineStages]
    /\ witnessPublished \in [SettlementIds -> BOOLEAN]
    /\ witnessValid \in [SettlementIds -> BOOLEAN]
    /\ rootAdmitted \in [SettlementIds -> BOOLEAN]
    /\ rootIncluded \in [SettlementIds -> BOOLEAN]
    /\ replayValid \in [SettlementIds -> BOOLEAN]
    /\ deadlinePassed \in [SettlementIds -> BOOLEAN]
    /\ validChallenge \in [SettlementIds -> BOOLEAN]
    /\ settlementFinalized \in [SettlementIds -> BOOLEAN]
    /\ feeReleased \in [SettlementIds -> BOOLEAN]
    /\ witnessReceipts \in Seq(WitnessReceiptType)
    /\ Len(witnessReceipts) <= 2
    /\ inclusionReceipts \in Seq(InclusionReceiptType)
    /\ Len(inclusionReceipts) <= 2
    /\ challengeReceipts \in Seq(ChallengeReceiptType)
    /\ Len(challengeReceipts) <= MaxChallengeReceipts
    /\ finalizationReceipts \in Seq(FinalizationReceiptType)
    /\ Len(finalizationReceipts) <= 2
    /\ feeReleaseReceipts \in Seq(FeeReleaseReceiptType)
    /\ Len(feeReleaseReceipts) <= 2
    /\ feeEscrow \in [SettlementIds -> 0..FeePerSettlement]
    /\ finalizedFees \in 0..InitialFeeTotal
    /\ bridgeBurned \in 0..InitialFeeTotal
    /\ bridgeTreasury \in 0..InitialFeeTotal
    /\ bridgeValidator \in 0..InitialFeeTotal
    /\ publishedCount \in 0..2
    /\ durableVersion \in 0..MaxDurableVersion
    /\ proofDepth \in 0..MaxProofDepth
    /\ failoverUsed \in BOOLEAN
    /\ lastDecision \in DecisionType

SingleAuthoritativeWriter ==
    Cardinality({node \in Nodes : CanonicalWriter(node)}) <= 1

WitnessChainConsistent ==
    /\ Len(witnessReceipts) = publishedCount
    /\ \A index \in WitnessReceiptIndices :
        /\ witnessReceipts[index].sequence = index
        /\ witnessReceipts[index].settlementId = SettlementAt(index)
        /\ witnessReceipts[index].previousCheckpoint = index - 1
        /\ witnessReceipts[index].previousReceipt = index - 1
        /\ witnessPublished[SettlementAt(index)]

InclusionChainConsistent ==
    /\ Len(inclusionReceipts) = Cardinality(IncludedSettlements)
    /\ \A index \in InclusionReceiptIndices :
        /\ inclusionReceipts[index].sequence = index
        /\ inclusionReceipts[index].previousReceipt = index - 1
        /\ rootIncluded[inclusionReceipts[index].settlementId]
    /\ \A left, right \in InclusionReceiptIndices :
        left # right => inclusionReceipts[left].settlementId #
            inclusionReceipts[right].settlementId

ChallengeChainConsistent ==
    /\ \A index \in ChallengeReceiptIndices :
        /\ challengeReceipts[index].sequence = index
        /\ challengeReceipts[index].previousReceipt = index - 1
        /\ challengeReceipts[index].valid =>
            validChallenge[challengeReceipts[index].settlementId]
    /\ \A settlement \in SettlementIds :
        Cardinality({index \in ChallengeReceiptIndices :
            challengeReceipts[index].settlementId = settlement /\
                challengeReceipts[index].valid}) <= 1

FinalizationChainConsistent ==
    /\ Len(finalizationReceipts) = Cardinality(FinalizedSettlements)
    /\ \A index \in FinalizationReceiptIndices :
        /\ finalizationReceipts[index].sequence = index
        /\ finalizationReceipts[index].previousReceipt = index - 1
        /\ settlementFinalized[finalizationReceipts[index].settlementId]
    /\ \A left, right \in FinalizationReceiptIndices :
        left # right => finalizationReceipts[left].settlementId #
            finalizationReceipts[right].settlementId

FeeReleaseChainConsistent ==
    /\ Len(feeReleaseReceipts) = Cardinality(ReleasedSettlements)
    /\ \A index \in FeeReleaseReceiptIndices :
        LET receipt == feeReleaseReceipts[index]
        IN /\ receipt.sequence = index
           /\ receipt.previousReceipt = index - 1
           /\ receipt.fee = FeePerSettlement
           /\ feeReleased[receipt.settlementId]
           /\ settlementFinalized[receipt.settlementId]
    /\ \A left, right \in FeeReleaseReceiptIndices :
        left # right => feeReleaseReceipts[left].settlementId #
            feeReleaseReceipts[right].settlementId

AdmissionAloneNeverEstablishesSettlement ==
    \A settlement \in SettlementIds :
        rootAdmitted[settlement] /\ ~rootIncluded[settlement] =>
            /\ ~settlementFinalized[settlement]
            /\ ~feeReleased[settlement]

FinalizationRequiresCanonicalInclusion ==
    \A settlement \in SettlementIds :
        settlementFinalized[settlement] => rootIncluded[settlement]

FinalizationRequiresValidWitness ==
    \A settlement \in SettlementIds :
        settlementFinalized[settlement] =>
            /\ witnessPublished[settlement]
            /\ witnessValid[settlement]
            /\ replayValid[settlement]

NoFinalizationBeforeChallengeDeadline ==
    \A settlement \in SettlementIds :
        settlementFinalized[settlement] => deadlinePassed[settlement]

ValidChallengesPreventFinalization ==
    \A settlement \in SettlementIds :
        validChallenge[settlement] => ~settlementFinalized[settlement]

ChallengedCommitmentsNeverReleaseFees ==
    \A settlement \in SettlementIds :
        validChallenge[settlement] =>
            /\ ~feeReleased[settlement]
            /\ feeEscrow[settlement] = FeePerSettlement

SettlementAndFeeReleaseAtMostOnce ==
    /\ Len(finalizationReceipts) <= Cardinality(SettlementIds)
    /\ Len(feeReleaseReceipts) <= Cardinality(SettlementIds)
    /\ \A settlement \in SettlementIds :
        Cardinality({index \in FinalizationReceiptIndices :
            finalizationReceipts[index].settlementId = settlement}) <= 1
    /\ \A settlement \in SettlementIds :
        Cardinality({index \in FeeReleaseReceiptIndices :
            feeReleaseReceipts[index].settlementId = settlement}) <= 1

BridgeAccountingConserved ==
    /\ finalizedFees + feeEscrow[S1] + feeEscrow[S2] = InitialFeeTotal
    /\ bridgeBurned + bridgeTreasury + bridgeValidator =
        Cardinality(FinalizedSettlements) * FeePerSettlement
    /\ bridgeBurned =
        Cardinality({settlement \in FinalizedSettlements :
            HighCapacity(settlement)}) * 2
    /\ bridgeTreasury =
        Cardinality({settlement \in FinalizedSettlements :
            HighCapacity(settlement)})

StageConsistency ==
    \A settlement \in SettlementIds :
        /\ feeReleased[settlement] =>
            /\ settlementFinalized[settlement]
            /\ hummingbirdStage[settlement] = "finalized"
            /\ peregrineStage[settlement] = "finalized"
        /\ validChallenge[settlement] =>
            /\ hummingbirdStage[settlement] = "challenged"
            /\ peregrineStage[settlement] = "challenged"
        /\ settlementFinalized[settlement] =>
            peregrineStage[settlement] = "finalized"
        /\ replayValid[settlement] /\ ~settlementFinalized[settlement] /\
                ~validChallenge[settlement] =>
            /\ hummingbirdStage[settlement] = "settled_pending_challenge"
            /\ peregrineStage[settlement] = "pending_challenge"
        /\ rootIncluded[settlement] => rootAdmitted[settlement]
        /\ rootAdmitted[settlement] => witnessPublished[settlement]

OnlyCurrentFenceMayMutate ==
    lastDecision.outcome \in HummingbirdMutationOutcomes =>
        /\ lastDecision.canonicalActive
        /\ lastDecision.writerToken = lastDecision.canonicalToken

AtomicSettlementUpdates ==
    /\ lastDecision.outcome \in MutationOutcomes =>
        lastDecision.durableAfter = lastDecision.durableBefore + 1
    /\ lastDecision.outcome = "publish" =>
        lastDecision.witnessAfter = lastDecision.witnessBefore + 1
    /\ lastDecision.outcome = "include_root" =>
        lastDecision.inclusionAfter = lastDecision.inclusionBefore + 1
    /\ lastDecision.outcome \in {"invalid_challenge", "valid_challenge"} =>
        lastDecision.challengeAfter = lastDecision.challengeBefore + 1
    /\ lastDecision.outcome = "finalize" =>
        lastDecision.finalizationAfter = lastDecision.finalizationBefore + 1
    /\ lastDecision.outcome = "release_fee" =>
        lastDecision.releaseAfter = lastDecision.releaseBefore + 1

RejectsDoNotMutate ==
    lastDecision.outcome \in RejectOutcomes =>
        /\ lastDecision.durableBefore = lastDecision.durableAfter
        /\ lastDecision.witnessBefore = lastDecision.witnessAfter
        /\ lastDecision.inclusionBefore = lastDecision.inclusionAfter
        /\ lastDecision.challengeBefore = lastDecision.challengeAfter
        /\ lastDecision.finalizationBefore = lastDecision.finalizationAfter
        /\ lastDecision.releaseBefore = lastDecision.releaseAfter

CrashRestartFailoverPreserveDurableState ==
    lastDecision.outcome \in ControlOutcomes =>
        /\ lastDecision.durableBefore = lastDecision.durableAfter
        /\ lastDecision.witnessBefore = lastDecision.witnessAfter
        /\ lastDecision.inclusionBefore = lastDecision.inclusionAfter
        /\ lastDecision.challengeBefore = lastDecision.challengeAfter
        /\ lastDecision.finalizationBefore = lastDecision.finalizationAfter
        /\ lastDecision.releaseBefore = lastDecision.releaseAfter

FeeReleaseFencingTokensMonotonic ==
    \A index \in 2..Len(feeReleaseReceipts) :
        feeReleaseReceipts[index - 1].fencingToken <=
            feeReleaseReceipts[index].fencingToken

SafetyInvariant ==
    /\ TypeOK
    /\ SingleAuthoritativeWriter
    /\ WitnessChainConsistent
    /\ InclusionChainConsistent
    /\ ChallengeChainConsistent
    /\ FinalizationChainConsistent
    /\ FeeReleaseChainConsistent
    /\ AdmissionAloneNeverEstablishesSettlement
    /\ FinalizationRequiresCanonicalInclusion
    /\ FinalizationRequiresValidWitness
    /\ NoFinalizationBeforeChallengeDeadline
    /\ ValidChallengesPreventFinalization
    /\ ChallengedCommitmentsNeverReleaseFees
    /\ SettlementAndFeeReleaseAtMostOnce
    /\ BridgeAccountingConserved
    /\ StageConsistency
    /\ OnlyCurrentFenceMayMutate
    /\ AtomicSettlementUpdates
    /\ RejectsDoNotMutate
    /\ CrashRestartFailoverPreserveDurableState
    /\ FeeReleaseFencingTokensMonotonic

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

W1 == WitnessReceipt(1, S1, 0, 0)
I1 == InclusionReceipt(1, S1, 0)
F1 == FinalizationReceipt(1, S1, 0)
R1 == FeeReleaseReceipt(1, S1, 0, 1, N1, 0)
C1 == ChallengeReceipt(1, S1, TRUE, 0)

Harness == /\ proofDepth = 0 /\ lastDecision = NoOpDecision

LeaderOneEmptyHarness ==
    /\ LeaderOne
    /\ hummingbirdStage = InitialHummingbirdStages
    /\ peregrineStage = InitialPeregrineStages
    /\ witnessPublished = AllFalse
    /\ witnessValid = AllFalse
    /\ rootAdmitted = AllFalse
    /\ rootIncluded = AllFalse
    /\ replayValid = AllFalse
    /\ deadlinePassed = AllFalse
    /\ validChallenge = AllFalse
    /\ settlementFinalized = AllFalse
    /\ feeReleased = AllFalse
    /\ witnessReceipts = << >>
    /\ inclusionReceipts = << >>
    /\ challengeReceipts = << >>
    /\ finalizationReceipts = << >>
    /\ feeReleaseReceipts = << >>
    /\ feeEscrow = InitialEscrow
    /\ finalizedFees = 0
    /\ bridgeBurned = 0
    /\ bridgeTreasury = 0
    /\ bridgeValidator = 0
    /\ publishedCount = 0
    /\ durableVersion = 0
    /\ Harness

LeaderOnePendingHarness ==
    /\ LeaderOne
    /\ hummingbirdStage = StageMap(
           "settled_pending_challenge", "included_pending_settlement")
    /\ peregrineStage = StageMap("pending_challenge", "unknown")
    /\ witnessPublished = BoolMap(TRUE, FALSE)
    /\ witnessValid = BoolMap(TRUE, FALSE)
    /\ rootAdmitted = BoolMap(TRUE, FALSE)
    /\ rootIncluded = BoolMap(TRUE, FALSE)
    /\ replayValid = BoolMap(TRUE, FALSE)
    /\ deadlinePassed = BoolMap(TRUE, FALSE)
    /\ validChallenge = AllFalse
    /\ settlementFinalized = AllFalse
    /\ feeReleased = AllFalse
    /\ witnessReceipts = <<W1>>
    /\ inclusionReceipts = <<I1>>
    /\ challengeReceipts = << >>
    /\ finalizationReceipts = << >>
    /\ feeReleaseReceipts = << >>
    /\ feeEscrow = InitialEscrow
    /\ finalizedFees = 0
    /\ bridgeBurned = 0
    /\ bridgeTreasury = 0
    /\ bridgeValidator = 0
    /\ publishedCount = 1
    /\ durableVersion = 5
    /\ Harness

LeaderOneFinalizedHarness ==
    /\ LeaderOne
    /\ hummingbirdStage = StageMap(
           "settled_pending_challenge", "included_pending_settlement")
    /\ peregrineStage = StageMap("finalized", "unknown")
    /\ witnessPublished = BoolMap(TRUE, FALSE)
    /\ witnessValid = BoolMap(TRUE, FALSE)
    /\ rootAdmitted = BoolMap(TRUE, FALSE)
    /\ rootIncluded = BoolMap(TRUE, FALSE)
    /\ replayValid = BoolMap(TRUE, FALSE)
    /\ deadlinePassed = BoolMap(TRUE, FALSE)
    /\ validChallenge = AllFalse
    /\ settlementFinalized = BoolMap(TRUE, FALSE)
    /\ feeReleased = AllFalse
    /\ witnessReceipts = <<W1>>
    /\ inclusionReceipts = <<I1>>
    /\ challengeReceipts = << >>
    /\ finalizationReceipts = <<F1>>
    /\ feeReleaseReceipts = << >>
    /\ feeEscrow = InitialEscrow
    /\ finalizedFees = 0
    /\ bridgeBurned = 0
    /\ bridgeTreasury = 0
    /\ bridgeValidator = FeePerSettlement
    /\ publishedCount = 1
    /\ durableVersion = 6
    /\ Harness

TakeoverReleasedHarness ==
    /\ LeaderTwoAfterTakeover
    /\ hummingbirdStage = StageMap("finalized", "included_pending_settlement")
    /\ peregrineStage = StageMap("finalized", "unknown")
    /\ witnessPublished = BoolMap(TRUE, FALSE)
    /\ witnessValid = BoolMap(TRUE, FALSE)
    /\ rootAdmitted = BoolMap(TRUE, FALSE)
    /\ rootIncluded = BoolMap(TRUE, FALSE)
    /\ replayValid = BoolMap(TRUE, FALSE)
    /\ deadlinePassed = BoolMap(TRUE, FALSE)
    /\ validChallenge = AllFalse
    /\ settlementFinalized = BoolMap(TRUE, FALSE)
    /\ feeReleased = BoolMap(TRUE, FALSE)
    /\ witnessReceipts = <<W1>>
    /\ inclusionReceipts = <<I1>>
    /\ challengeReceipts = << >>
    /\ finalizationReceipts = <<F1>>
    /\ feeReleaseReceipts = <<R1>>
    /\ feeEscrow = EscrowMap(0, FeePerSettlement)
    /\ finalizedFees = FeePerSettlement
    /\ bridgeBurned = 0
    /\ bridgeTreasury = 0
    /\ bridgeValidator = FeePerSettlement
    /\ publishedCount = 1
    /\ durableVersion = 7
    /\ Harness

LeaderOneChallengedHarness ==
    /\ LeaderOne
    /\ hummingbirdStage = StageMap("challenged", "included_pending_settlement")
    /\ peregrineStage = StageMap("challenged", "unknown")
    /\ witnessPublished = BoolMap(TRUE, FALSE)
    /\ witnessValid = AllFalse
    /\ rootAdmitted = BoolMap(TRUE, FALSE)
    /\ rootIncluded = BoolMap(TRUE, FALSE)
    /\ replayValid = BoolMap(TRUE, FALSE)
    /\ deadlinePassed = BoolMap(TRUE, FALSE)
    /\ validChallenge = BoolMap(TRUE, FALSE)
    /\ settlementFinalized = AllFalse
    /\ feeReleased = AllFalse
    /\ witnessReceipts = <<W1>>
    /\ inclusionReceipts = <<I1>>
    /\ challengeReceipts = <<C1>>
    /\ finalizationReceipts = << >>
    /\ feeReleaseReceipts = << >>
    /\ feeEscrow = InitialEscrow
    /\ finalizedFees = 0
    /\ bridgeBurned = 0
    /\ bridgeTreasury = 0
    /\ bridgeValidator = 0
    /\ publishedCount = 1
    /\ durableVersion = 7
    /\ Harness

ConsecutionInit ==
    Init \/ LeaderOneEmptyHarness \/ LeaderOnePendingHarness \/
    LeaderOneFinalizedHarness \/ TakeoverReleasedHarness \/
    LeaderOneChallengedHarness

LivenessInit == LeaderOneEmptyHarness

LivenessPublish == PublishAny /\ UNCHANGED proofDepth
LivenessSubmit == SubmitAny /\ UNCHANGED proofDepth
LivenessInclude == IncludeAny /\ UNCHANGED proofDepth
LivenessReplay == ReplayAny /\ UNCHANGED proofDepth
LivenessDeadline == DeadlineAny /\ UNCHANGED proofDepth
LivenessFinalize == FinalizeAny /\ UNCHANGED proofDepth
LivenessRelease == ReleaseFeeAny /\ UNCHANGED proofDepth

LivenessNext ==
    \/ LivenessPublish
    \/ LivenessSubmit
    \/ LivenessInclude
    \/ LivenessReplay
    \/ LivenessDeadline
    \/ LivenessFinalize
    \/ LivenessRelease

LivenessSpec ==
    /\ LivenessInit
    /\ [][LivenessNext]_vars
    /\ WF_vars(LivenessPublish)
    /\ WF_vars(LivenessSubmit)
    /\ WF_vars(LivenessInclude)
    /\ WF_vars(LivenessReplay)
    /\ WF_vars(LivenessDeadline)
    /\ WF_vars(LivenessFinalize)
    /\ WF_vars(LivenessRelease)

EventualFinalizationAndFeeRelease ==
    <>(Len(finalizationReceipts) = 2 /\ Len(feeReleaseReceipts) = 2)

=============================================================================
