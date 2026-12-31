-------------------- MODULE HummingbirdTransferExecution --------------------
\* Bounded execution model for Hummingbird's V7-V9 PostgreSQL authority.
\*
\* EligibleV2 models an already authenticated, deposit-funded V2 reservation.
\* VerifiedDeposit models an accepted Peregrine Deposit event. Receipt links
\* model collision-free BLAKE3 identifiers. The model checks transition design;
\* it does not prove ML-DSA, BLAKE3, PostgreSQL, Java, or SQL correctness.

EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS
    Nodes,
    Accounts,
    TxIds,
    NoNode,
    N1,
    N2,
    A1,
    A2,
    T1,
    T2,
    MaxBalance,
    MaxAmount,
    MaxFee,
    MaxNonce,
    MaxEntries,
    MaxToken,
    MaxBootEpoch,
    MaxProofDepth,
    EnablePendingGuardMutant

ASSUME /\ Nodes = {N1, N2}
       /\ Accounts = {A1, A2}
       /\ TxIds = {T1, T2}
       /\ N1 # N2
       /\ A1 # A2
       /\ T1 # T2
       /\ NoNode \notin Nodes
       /\ Nodes \cap Accounts = {}
       /\ Nodes \cap TxIds = {}
       /\ Accounts \cap TxIds = {}
       /\ MaxBalance >= 4
       /\ MaxAmount >= 1
       /\ MaxFee >= 1
       /\ MaxNonce >= 2
       /\ MaxEntries = 2
       /\ MaxToken >= 2
       /\ MaxBootEpoch >= 1
       /\ MaxProofDepth >= 1
       /\ EnablePendingGuardMutant \in BOOLEAN

EntryStatuses == {"pending", "executed_pending_block"}
ReservationStatuses == {"reserved", "executed_fee_escrowed"}
MutationOutcomes == {"deposit", "reserve", "execute"}
ControlOutcomes == {"none", "acquire", "release", "expire", "observe",
                    "pause", "resume", "restart"}
RejectOutcomes == {"stale_fence", "idempotent_retry", "out_of_order"}
DecisionOutcomes == MutationOutcomes \union ControlOutcomes \union RejectOutcomes
MaxCost == MaxAmount + MaxFee
MaxRevision == (MaxBalance * Cardinality(Accounts)) + (4 * MaxEntries)

EntryType == [
    sequence : 1..MaxEntries,
    transactionId : TxIds,
    sender : Accounts,
    recipient : Accounts,
    amount : 1..MaxAmount,
    fee : 0..MaxFee,
    nonce : 1..MaxNonce,
    status : EntryStatuses,
    fencingToken : 1..MaxToken
]

ReservationType == [
    sequence : 1..MaxEntries,
    transactionId : TxIds,
    sender : Accounts,
    recipient : Accounts,
    amount : 1..MaxAmount,
    fee : 0..MaxFee,
    nonce : 1..MaxNonce,
    status : ReservationStatuses,
    fencingToken : 1..MaxToken
]

ExecutionReceiptType == [
    receiptSequence : 1..MaxEntries,
    admissionSequence : 1..MaxEntries,
    transactionId : TxIds,
    sender : Accounts,
    recipient : Accounts,
    amount : 1..MaxAmount,
    fee : 0..MaxFee,
    nonce : 1..MaxNonce,
    previousReceipt : 0..MaxEntries,
    previousAccountRevision : 0..MaxRevision,
    resultingAccountRevision : 0..MaxRevision,
    previousInboxStatusRevision : 0..MaxEntries,
    resultingInboxStatusRevision : 0..MaxEntries,
    previousExecutionRevision : 0..MaxEntries,
    resultingExecutionRevision : 0..MaxEntries,
    previousReservationStatusRevision : 0..MaxEntries,
    resultingReservationStatusRevision : 0..MaxEntries,
    previousExecutedNonceRevision : 0..MaxEntries,
    resultingExecutedNonceRevision : 0..MaxEntries,
    previousRecipientAvailable : 0..MaxBalance,
    resultingRecipientAvailable : 0..MaxBalance,
    previousSenderNonce : 0..MaxNonce,
    resultingSenderNonce : 0..MaxNonce,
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
    deposited,
    available,
    reserved,
    reservedNonce,
    executedNonce,
    inbox,
    reservations,
    executionReceipts,
    nextExecutionSequence,
    feeEscrow,
    depositCount,
    admissionRevision,
    reservationAdmissionRevision,
    accountRevision,
    inboxStatusRevision,
    executionRevision,
    reservationStatusRevision,
    executedNonceRevision,
    durableVersion,
    proofDepth,
    lastDecision

leaseVars == <<dbHolder, dbToken, leaseActive>>
localVars == <<nodeUp, bootEpoch, localBelievesLeader, localBoot, localToken>>
authorityVars == <<deposited, available, reserved, reservedNonce,
                   executedNonce, inbox, reservations, executionReceipts,
                   nextExecutionSequence, feeEscrow, depositCount,
                   admissionRevision, reservationAdmissionRevision,
                   accountRevision, inboxStatusRevision, executionRevision,
                   reservationStatusRevision, executedNonceRevision,
                   durableVersion>>
vars == <<leaseVars, localVars, authorityVars, proofDepth, lastDecision>>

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
TokenMap(node, token) ==
    [candidate \in Nodes |-> IF candidate = node THEN token ELSE 0]
DualLeaderMap == [node \in Nodes |-> TRUE]
TakeoverTokens == [node \in Nodes |-> IF node = N1 THEN 1 ELSE 2]

InboxIndices == 1..Len(inbox)
ReservationIndices == 1..Len(reservations)
ReceiptIndices == 1..Len(executionReceipts)
InboxTxIds == {inbox[index].transactionId : index \in InboxIndices}
ReceiptTxIds ==
    {executionReceipts[index].transactionId : index \in ReceiptIndices}
SenderInboxIndices(sender) ==
    {index \in InboxIndices : inbox[index].sender = sender}
SenderExecutedIndices(sender) ==
    {index \in InboxIndices :
        inbox[index].sender = sender /\
        inbox[index].status = "executed_pending_block"}
SenderAdmissionNonces(sender) ==
    {inbox[index].nonce : index \in SenderInboxIndices(sender)}
SenderExecutionNonces(sender) ==
    {inbox[index].nonce : index \in SenderExecutedIndices(sender)}

TotalDeposited == deposited[A1] + deposited[A2]
TotalAvailable == available[A1] + available[A2]
TotalReserved == reserved[A1] + reserved[A2]
PendingCostAt(index) ==
    IF index \in ReservationIndices /\ reservations[index].status = "reserved"
    THEN reservations[index].amount + reservations[index].fee
    ELSE 0
PendingReservationTotal == PendingCostAt(1) + PendingCostAt(2)
ReceiptFeeAt(index) ==
    IF index \in ReceiptIndices THEN executionReceipts[index].fee ELSE 0
ReceiptFeeTotal == ReceiptFeeAt(1) + ReceiptFeeAt(2)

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
    /\ deposited = ZeroAccounts
    /\ available = ZeroAccounts
    /\ reserved = ZeroAccounts
    /\ reservedNonce = ZeroAccounts
    /\ executedNonce = ZeroAccounts
    /\ inbox = << >>
    /\ reservations = << >>
    /\ executionReceipts = << >>
    /\ nextExecutionSequence = 1
    /\ feeEscrow = 0
    /\ depositCount = 0
    /\ admissionRevision = 0
    /\ reservationAdmissionRevision = 0
    /\ accountRevision = 0
    /\ inboxStatusRevision = 0
    /\ executionRevision = 0
    /\ reservationStatusRevision = 0
    /\ executedNonceRevision = 0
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
    /\ UNCHANGED <<nodeUp, bootEpoch, authorityVars>>
    /\ lastDecision' = Decision("acquire", durableVersion, durableVersion,
                                dbToken + 1, dbToken + 1, TRUE)

Release(node) ==
    /\ CanonicalWriter(node)
    /\ leaseActive' = FALSE
    /\ localBelievesLeader' = [localBelievesLeader EXCEPT ![node] = FALSE]
    /\ UNCHANGED <<dbHolder, dbToken, nodeUp, bootEpoch, localBoot,
                    localToken, authorityVars>>
    /\ lastDecision' = Decision("release", durableVersion, durableVersion,
                                localToken[node], dbToken, TRUE)

ExpireLease ==
    /\ leaseActive
    /\ leaseActive' = FALSE
    /\ UNCHANGED <<dbHolder, dbToken, localVars, authorityVars>>
    /\ lastDecision' = Decision("expire", durableVersion, durableVersion,
                                0, dbToken, FALSE)

ObserveLease(node) ==
    LET owns == leaseActive /\ dbHolder = node /\ nodeUp[node]
    IN /\ nodeUp[node]
       /\ localBelievesLeader' = [localBelievesLeader EXCEPT ![node] = owns]
       /\ localBoot' = [localBoot EXCEPT ![node] = bootEpoch[node]]
       /\ localToken' = [localToken EXCEPT ![node] = dbToken]
       /\ UNCHANGED <<leaseVars, nodeUp, bootEpoch, authorityVars>>
       /\ lastDecision' = Decision("observe", durableVersion, durableVersion,
                                   dbToken, dbToken, owns)

Pause(node) ==
    /\ nodeUp[node]
    /\ nodeUp' = [nodeUp EXCEPT ![node] = FALSE]
    /\ UNCHANGED <<leaseVars, bootEpoch, localBelievesLeader, localBoot,
                    localToken, authorityVars>>
    /\ lastDecision' = Decision("pause", durableVersion, durableVersion,
                                localToken[node], dbToken, CanonicalWriter(node))

Resume(node) ==
    /\ ~nodeUp[node]
    /\ nodeUp' = [nodeUp EXCEPT ![node] = TRUE]
    /\ UNCHANGED <<leaseVars, bootEpoch, localBelievesLeader, localBoot,
                    localToken, authorityVars>>
    /\ lastDecision' = Decision("resume", durableVersion, durableVersion,
                                localToken[node], dbToken, FALSE)

Restart(node) ==
    /\ bootEpoch[node] < MaxBootEpoch
    /\ nodeUp' = [nodeUp EXCEPT ![node] = TRUE]
    /\ bootEpoch' = [bootEpoch EXCEPT ![node] = @ + 1]
    /\ localBelievesLeader' = [localBelievesLeader EXCEPT ![node] = FALSE]
    /\ localBoot' = [localBoot EXCEPT ![node] = bootEpoch[node] + 1]
    /\ localToken' = [localToken EXCEPT ![node] = 0]
    /\ UNCHANGED <<leaseVars, authorityVars>>
    /\ lastDecision' = Decision("restart", durableVersion, durableVersion,
                                0, dbToken, FALSE)

VerifiedDeposit(node, account, amount) ==
    /\ CanonicalWriter(node)
    /\ amount \in 1..MaxAmount
    /\ deposited[account] + amount <= MaxBalance
    /\ available[account] + amount <= MaxBalance
    /\ deposited' = [deposited EXCEPT ![account] = @ + amount]
    /\ available' = [available EXCEPT ![account] = @ + amount]
    /\ depositCount' = depositCount + 1
    /\ accountRevision' = accountRevision + 1
    /\ durableVersion' = durableVersion + 1
    /\ UNCHANGED <<leaseVars, localVars, reserved, reservedNonce,
                    executedNonce, inbox, reservations, executionReceipts,
                    nextExecutionSequence, feeEscrow, admissionRevision,
                    reservationAdmissionRevision, inboxStatusRevision,
                    executionRevision, reservationStatusRevision,
                    executedNonceRevision>>
    /\ lastDecision' = Decision("deposit", durableVersion, durableVersion + 1,
                                localToken[node], dbToken, CanonicalWriter(node))

PendingEntry(sequence, tx, sender, recipient, amount, fee, nonce, token) ==
    [sequence |-> sequence,
     transactionId |-> tx,
     sender |-> sender,
     recipient |-> recipient,
     amount |-> amount,
     fee |-> fee,
     nonce |-> nonce,
     status |-> "pending",
     fencingToken |-> token]

PendingReservation(sequence, tx, sender, recipient, amount, fee, nonce, token) ==
    [sequence |-> sequence,
     transactionId |-> tx,
     sender |-> sender,
     recipient |-> recipient,
     amount |-> amount,
     fee |-> fee,
     nonce |-> nonce,
     status |-> "reserved",
     fencingToken |-> token]

ReserveTransfer(node, sender, recipient, tx, amount, fee, nonce) ==
    LET cost == amount + fee
        sequence == Len(inbox) + 1
    IN /\ CanonicalWriter(node)
       /\ tx \notin InboxTxIds
       /\ Len(inbox) < MaxEntries
       /\ amount \in 1..MaxAmount
       /\ fee \in 0..MaxFee
       /\ nonce = reservedNonce[sender] + 1
       /\ nonce <= MaxNonce
       /\ available[sender] >= cost
       /\ reserved[sender] + cost <= MaxBalance
       /\ inbox' = Append(inbox,
            PendingEntry(sequence, tx, sender, recipient, amount, fee, nonce,
                         localToken[node]))
       /\ reservations' = Append(reservations,
            PendingReservation(sequence, tx, sender, recipient, amount, fee,
                               nonce, localToken[node]))
       /\ available' = [available EXCEPT ![sender] = @ - cost]
       /\ reserved' = [reserved EXCEPT ![sender] = @ + cost]
       /\ reservedNonce' = [reservedNonce EXCEPT ![sender] = nonce]
       /\ admissionRevision' = admissionRevision + 1
       /\ reservationAdmissionRevision' = reservationAdmissionRevision + 1
       /\ accountRevision' = accountRevision + 1
       /\ durableVersion' = durableVersion + 1
       /\ UNCHANGED <<leaseVars, localVars, deposited, executedNonce,
                       executionReceipts, nextExecutionSequence, feeEscrow,
                       depositCount, inboxStatusRevision, executionRevision,
                       reservationStatusRevision, executedNonceRevision>>
       /\ lastDecision' = Decision("reserve", durableVersion,
                                   durableVersion + 1, localToken[node], dbToken,
                                   CanonicalWriter(node))

ExecutionReceipt(receiptSequence, entry, previous, token,
                 previousAccount, previousInboxStatus, previousExecution,
                 previousReservationStatus, previousNonceRevision,
                 previousRecipientAvailable, previousSenderNonce) ==
    [receiptSequence |-> receiptSequence,
     admissionSequence |-> entry.sequence,
     transactionId |-> entry.transactionId,
     sender |-> entry.sender,
     recipient |-> entry.recipient,
     amount |-> entry.amount,
     fee |-> entry.fee,
     nonce |-> entry.nonce,
     previousReceipt |-> previous,
     previousAccountRevision |-> previousAccount,
     resultingAccountRevision |-> previousAccount + 1,
     previousInboxStatusRevision |-> previousInboxStatus,
     resultingInboxStatusRevision |-> previousInboxStatus + 1,
     previousExecutionRevision |-> previousExecution,
     resultingExecutionRevision |-> previousExecution + 1,
     previousReservationStatusRevision |-> previousReservationStatus,
     resultingReservationStatusRevision |-> previousReservationStatus + 1,
     previousExecutedNonceRevision |-> previousNonceRevision,
     resultingExecutedNonceRevision |-> previousNonceRevision + 1,
     previousRecipientAvailable |-> previousRecipientAvailable,
     resultingRecipientAvailable |-> previousRecipientAvailable + entry.amount,
     previousSenderNonce |-> previousSenderNonce,
     resultingSenderNonce |-> entry.nonce,
     fencingToken |-> token]

ExecutionCandidate(index) ==
    LET entry == inbox[index]
        reservation == reservations[index]
    IN /\ entry.transactionId = reservation.transactionId
       /\ entry.sequence = reservation.sequence
       /\ entry.sender = reservation.sender
       /\ entry.recipient = reservation.recipient
       /\ entry.amount = reservation.amount
       /\ entry.fee = reservation.fee
       /\ entry.nonce = reservation.nonce

CommittedPendingGuard(index) ==
    /\ index = nextExecutionSequence
    /\ inbox[index].status = "pending"
    /\ reservations[index].status = "reserved"
    /\ inbox[index].transactionId \notin ReceiptTxIds
    /\ inbox[index].nonce = executedNonce[inbox[index].sender] + 1

ExecuteTransfer(node, index) ==
    LET entry == inbox[index]
        receipt == ExecutionReceipt(
            Len(executionReceipts) + 1, entry, Len(executionReceipts),
            localToken[node], accountRevision, inboxStatusRevision,
            executionRevision, reservationStatusRevision,
            executedNonceRevision, available[entry.recipient],
            executedNonce[entry.sender])
    IN /\ CanonicalWriter(node)
       /\ index \in InboxIndices
       /\ ExecutionCandidate(index)
       /\ EnablePendingGuardMutant \/ CommittedPendingGuard(index)
       /\ reserved[entry.sender] >= entry.amount
       /\ available[entry.recipient] + entry.amount <= MaxBalance
       /\ inbox' = [inbox EXCEPT ![index].status = "executed_pending_block"]
       /\ reservations' =
            [reservations EXCEPT ![index].status = "executed_fee_escrowed"]
       /\ available' = [available EXCEPT
            ![entry.recipient] = @ + entry.amount]
       /\ reserved' = [reserved EXCEPT
            ![entry.sender] = @ - entry.amount]
       /\ executedNonce' = [executedNonce EXCEPT
            ![entry.sender] = entry.nonce]
       /\ executionReceipts' = Append(executionReceipts, receipt)
       /\ nextExecutionSequence' =
            IF index = nextExecutionSequence
            THEN nextExecutionSequence + 1
            ELSE nextExecutionSequence
       /\ feeEscrow' = feeEscrow + entry.fee
       /\ accountRevision' = accountRevision + 1
       /\ inboxStatusRevision' = inboxStatusRevision + 1
       /\ executionRevision' = executionRevision + 1
       /\ reservationStatusRevision' = reservationStatusRevision + 1
       /\ executedNonceRevision' = executedNonceRevision + 1
       /\ durableVersion' = durableVersion + 1
       /\ UNCHANGED <<leaseVars, localVars, deposited, reservedNonce,
                       depositCount, admissionRevision,
                       reservationAdmissionRevision>>
       /\ lastDecision' = Decision("execute", durableVersion,
                                   durableVersion + 1, localToken[node], dbToken,
                                   CanonicalWriter(node))

RejectNoMutation(node, outcome) ==
    /\ LocalWriter(node)
    /\ outcome \in RejectOutcomes
    /\ UNCHANGED <<leaseVars, localVars, authorityVars>>
    /\ lastDecision' = Decision(outcome, durableVersion, durableVersion,
                                localToken[node], dbToken, CanonicalWriter(node))

RejectStaleFence(node) ==
    /\ StaleLocalWriter(node)
    /\ RejectNoMutation(node, "stale_fence")

RetryCommitted(node, tx) ==
    /\ tx \in ReceiptTxIds
    /\ RejectNoMutation(node, "idempotent_retry")

RejectOutOfOrder(node, index) ==
    /\ index \in InboxIndices
    /\ index # nextExecutionSequence
    /\ inbox[index].status = "pending"
    /\ RejectNoMutation(node, "out_of_order")

AcquireAny == \E node \in Nodes : Acquire(node)
ReleaseAny == \E node \in Nodes : Release(node)
ObserveAny == \E node \in Nodes : ObserveLease(node)
PauseAny == \E node \in Nodes : Pause(node)
ResumeAny == \E node \in Nodes : Resume(node)
RestartAny == \E node \in Nodes : Restart(node)
DepositAny ==
    \E node \in Nodes, account \in Accounts, amount \in 1..MaxAmount :
        VerifiedDeposit(node, account, amount)
ReserveAny ==
    \E node \in Nodes, sender \in Accounts, recipient \in Accounts,
       tx \in TxIds, amount \in 1..MaxAmount, fee \in 0..MaxFee,
       nonce \in 1..MaxNonce :
        ReserveTransfer(node, sender, recipient, tx, amount, fee, nonce)
ExecuteAny ==
    \E node \in Nodes, index \in 1..MaxEntries : ExecuteTransfer(node, index)
RejectStaleAny == \E node \in Nodes : RejectStaleFence(node)
RetryAny == \E node \in Nodes, tx \in TxIds : RetryCommitted(node, tx)
RejectOrderAny ==
    \E node \in Nodes, index \in 1..MaxEntries : RejectOutOfOrder(node, index)

Next ==
    \/ AcquireAny
    \/ ReleaseAny
    \/ ExpireLease
    \/ ObserveAny
    \/ PauseAny
    \/ ResumeAny
    \/ RestartAny
    \/ DepositAny
    \/ ReserveAny
    \/ ExecuteAny
    \/ RejectStaleAny
    \/ RetryAny
    \/ RejectOrderAny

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
    /\ deposited \in [Accounts -> 0..MaxBalance]
    /\ available \in [Accounts -> 0..MaxBalance]
    /\ reserved \in [Accounts -> 0..MaxBalance]
    /\ reservedNonce \in [Accounts -> 0..MaxNonce]
    /\ executedNonce \in [Accounts -> 0..MaxNonce]
    /\ inbox \in Seq(EntryType)
    /\ Len(inbox) <= MaxEntries
    /\ reservations \in Seq(ReservationType)
    /\ Len(reservations) <= MaxEntries
    /\ executionReceipts \in Seq(ExecutionReceiptType)
    /\ Len(executionReceipts) <= MaxEntries
    /\ nextExecutionSequence \in 1..(MaxEntries + 1)
    /\ feeEscrow \in 0..(MaxFee * MaxEntries)
    /\ depositCount \in 0..MaxRevision
    /\ admissionRevision \in 0..MaxEntries
    /\ reservationAdmissionRevision \in 0..MaxEntries
    /\ accountRevision \in 0..MaxRevision
    /\ inboxStatusRevision \in 0..MaxEntries
    /\ executionRevision \in 0..MaxEntries
    /\ reservationStatusRevision \in 0..MaxEntries
    /\ executedNonceRevision \in 0..MaxEntries
    /\ durableVersion \in 0..MaxRevision
    /\ proofDepth \in 0..MaxProofDepth
    /\ lastDecision \in DecisionType

SingleAuthoritativeWriter ==
    Cardinality({node \in Nodes : CanonicalWriter(node)}) <= 1

BalancesNonNegative ==
    \A account \in Accounts :
        available[account] >= 0 /\ reserved[account] >= 0

BalanceConservation ==
    TotalAvailable + TotalReserved = TotalDeposited

FeeEscrowBounded ==
    /\ feeEscrow >= 0
    /\ feeEscrow <= TotalReserved
    /\ feeEscrow = ReceiptFeeTotal

ReservedReconciliation ==
    TotalReserved = PendingReservationTotal + feeEscrow

AdmissionAndReservationBijection ==
    /\ Len(inbox) = Len(reservations)
    /\ \A index \in InboxIndices :
        LET entry == inbox[index]
            reservation == reservations[index]
        IN /\ entry.sequence = index
           /\ reservation.sequence = index
           /\ entry.transactionId = reservation.transactionId
           /\ entry.sender = reservation.sender
           /\ entry.recipient = reservation.recipient
           /\ entry.amount = reservation.amount
           /\ entry.fee = reservation.fee
           /\ entry.nonce = reservation.nonce

AdmissionNonceContiguous ==
    \A sender \in Accounts :
        /\ reservedNonce[sender] = Cardinality(SenderInboxIndices(sender))
        /\ SenderAdmissionNonces(sender) = 1..reservedNonce[sender]

ExecutionNonceContiguous ==
    \A sender \in Accounts :
        /\ executedNonce[sender] = Cardinality(SenderExecutedIndices(sender))
        /\ SenderExecutionNonces(sender) = 1..executedNonce[sender]

ExecutionIsFIFO ==
    /\ nextExecutionSequence = Len(executionReceipts) + 1
    /\ \A index \in InboxIndices :
        IF index <= Len(executionReceipts)
        THEN /\ inbox[index].status = "executed_pending_block"
             /\ reservations[index].status = "executed_fee_escrowed"
        ELSE /\ inbox[index].status = "pending"
             /\ reservations[index].status = "reserved"

ExecutionAtMostOnce ==
    \A left, right \in ReceiptIndices :
        left # right =>
            executionReceipts[left].transactionId #
                executionReceipts[right].transactionId

ExecutionReceiptBijection ==
    \A receiptIndex \in ReceiptIndices :
        LET receipt == executionReceipts[receiptIndex]
            entry == inbox[receipt.admissionSequence]
            reservation == reservations[receipt.admissionSequence]
        IN /\ receipt.receiptSequence = receiptIndex
           /\ receipt.admissionSequence = receiptIndex
           /\ receipt.transactionId = entry.transactionId
           /\ receipt.transactionId = reservation.transactionId
           /\ receipt.sender = entry.sender
           /\ receipt.recipient = entry.recipient
           /\ receipt.amount = entry.amount
           /\ receipt.fee = entry.fee
           /\ receipt.nonce = entry.nonce
           /\ entry.status = "executed_pending_block"
           /\ reservation.status = "executed_fee_escrowed"

ExecutionReceiptEffects ==
    \A index \in ReceiptIndices :
        LET receipt == executionReceipts[index]
        IN /\ receipt.previousReceipt = index - 1
           /\ receipt.resultingRecipientAvailable =
                  receipt.previousRecipientAvailable + receipt.amount
           /\ receipt.resultingSenderNonce = receipt.previousSenderNonce + 1
           /\ receipt.resultingSenderNonce = receipt.nonce
           /\ receipt.resultingAccountRevision =
                  receipt.previousAccountRevision + 1
           /\ receipt.resultingInboxStatusRevision =
                  receipt.previousInboxStatusRevision + 1
           /\ receipt.resultingExecutionRevision =
                  receipt.previousExecutionRevision + 1
           /\ receipt.resultingReservationStatusRevision =
                  receipt.previousReservationStatusRevision + 1
           /\ receipt.resultingExecutedNonceRevision =
                  receipt.previousExecutedNonceRevision + 1

AtomicExecutionRevisions ==
    /\ admissionRevision = Len(inbox)
    /\ reservationAdmissionRevision = Len(reservations)
    /\ inboxStatusRevision = Len(executionReceipts)
    /\ executionRevision = Len(executionReceipts)
    /\ reservationStatusRevision = Len(executionReceipts)
    /\ executedNonceRevision = Len(executionReceipts)
    /\ accountRevision = depositCount + Len(inbox) + Len(executionReceipts)
    /\ durableVersion = depositCount + Len(inbox) + Len(executionReceipts)

ReceiptLinksConsistent ==
    /\ \A index \in ReceiptIndices :
        executionReceipts[index].previousReceipt = index - 1
    /\ \A index \in 2..Len(executionReceipts) :
        executionReceipts[index - 1].fencingToken <=
            executionReceipts[index].fencingToken

OnlyCurrentFenceMayMutate ==
    lastDecision.outcome \in MutationOutcomes =>
        /\ lastDecision.canonicalActive
        /\ lastDecision.writerToken = lastDecision.canonicalToken

RejectsAndRetriesDoNotMutate ==
    lastDecision.outcome \in RejectOutcomes =>
        lastDecision.durableBefore = lastDecision.durableAfter

CrashRestartFailoverPreserveDurableState ==
    lastDecision.outcome \in ControlOutcomes =>
        lastDecision.durableBefore = lastDecision.durableAfter

MutationRevisionAccounting ==
    IF lastDecision.outcome \in MutationOutcomes
    THEN /\ lastDecision.durableAfter = lastDecision.durableBefore + 1
         /\ durableVersion = lastDecision.durableAfter
    ELSE lastDecision.durableAfter = lastDecision.durableBefore

SafetyInvariant ==
    /\ TypeOK
    /\ SingleAuthoritativeWriter
    /\ BalancesNonNegative
    /\ BalanceConservation
    /\ FeeEscrowBounded
    /\ ReservedReconciliation
    /\ AdmissionAndReservationBijection
    /\ AdmissionNonceContiguous
    /\ ExecutionNonceContiguous
    /\ ExecutionIsFIFO
    /\ ExecutionAtMostOnce
    /\ ExecutionReceiptBijection
    /\ ExecutionReceiptEffects
    /\ AtomicExecutionRevisions
    /\ ReceiptLinksConsistent
    /\ OnlyCurrentFenceMayMutate
    /\ RejectsAndRetriesDoNotMutate
    /\ CrashRestartFailoverPreserveDurableState
    /\ MutationRevisionAccounting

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

FundedAuthority ==
    /\ deposited = [account \in Accounts |-> IF account = A1 THEN 2 ELSE 0]
    /\ available = deposited
    /\ reserved = ZeroAccounts
    /\ reservedNonce = ZeroAccounts
    /\ executedNonce = ZeroAccounts
    /\ inbox = << >>
    /\ reservations = << >>
    /\ executionReceipts = << >>
    /\ nextExecutionSequence = 1
    /\ feeEscrow = 0
    /\ depositCount = 1
    /\ admissionRevision = 0
    /\ reservationAdmissionRevision = 0
    /\ accountRevision = 1
    /\ inboxStatusRevision = 0
    /\ executionRevision = 0
    /\ reservationStatusRevision = 0
    /\ executedNonceRevision = 0
    /\ durableVersion = 1

FirstPendingEntry(recipient) == PendingEntry(1, T1, A1, recipient, 1, 1, 1, 1)
FirstPendingReservation(recipient) ==
    PendingReservation(1, T1, A1, recipient, 1, 1, 1, 1)

PendingAuthority(recipient) ==
    /\ deposited = [account \in Accounts |-> IF account = A1 THEN 2 ELSE 0]
    /\ available = ZeroAccounts
    /\ reserved = [account \in Accounts |-> IF account = A1 THEN 2 ELSE 0]
    /\ reservedNonce = [account \in Accounts |-> IF account = A1 THEN 1 ELSE 0]
    /\ executedNonce = ZeroAccounts
    /\ inbox = <<FirstPendingEntry(recipient)>>
    /\ reservations = <<FirstPendingReservation(recipient)>>
    /\ executionReceipts = << >>
    /\ nextExecutionSequence = 1
    /\ feeEscrow = 0
    /\ depositCount = 1
    /\ admissionRevision = 1
    /\ reservationAdmissionRevision = 1
    /\ accountRevision = 2
    /\ inboxStatusRevision = 0
    /\ executionRevision = 0
    /\ reservationStatusRevision = 0
    /\ executedNonceRevision = 0
    /\ durableVersion = 2

FirstExecutedEntry(recipient) ==
    [FirstPendingEntry(recipient) EXCEPT !.status = "executed_pending_block"]
FirstExecutedReservation(recipient) ==
    [FirstPendingReservation(recipient) EXCEPT !.status = "executed_fee_escrowed"]
FirstExecutionReceipt(recipient) ==
    ExecutionReceipt(1, FirstPendingEntry(recipient), 0, 1, 2, 0, 0, 0, 0,
                     0, 0)

ExecutedAuthority(recipient) ==
    /\ deposited = [account \in Accounts |-> IF account = A1 THEN 2 ELSE 0]
    /\ available =
        [account \in Accounts |->
            IF account = recipient THEN 1 ELSE 0]
    /\ reserved = [account \in Accounts |-> IF account = A1 THEN 1 ELSE 0]
    /\ reservedNonce = [account \in Accounts |-> IF account = A1 THEN 1 ELSE 0]
    /\ executedNonce = [account \in Accounts |-> IF account = A1 THEN 1 ELSE 0]
    /\ inbox = <<FirstExecutedEntry(recipient)>>
    /\ reservations = <<FirstExecutedReservation(recipient)>>
    /\ executionReceipts = <<FirstExecutionReceipt(recipient)>>
    /\ nextExecutionSequence = 2
    /\ feeEscrow = 1
    /\ depositCount = 1
    /\ admissionRevision = 1
    /\ reservationAdmissionRevision = 1
    /\ accountRevision = 3
    /\ inboxStatusRevision = 1
    /\ executionRevision = 1
    /\ reservationStatusRevision = 1
    /\ executedNonceRevision = 1
    /\ durableVersion = 3

Harness(decision) ==
    /\ proofDepth = 0
    /\ lastDecision = decision

FundedHarness ==
    /\ LeaderOne
    /\ FundedAuthority
    /\ Harness(Decision("deposit", 0, 1, 1, 1, TRUE))

PendingHarness ==
    /\ LeaderOne
    /\ PendingAuthority(A2)
    /\ Harness(Decision("reserve", 1, 2, 1, 1, TRUE))

SelfPendingHarness ==
    /\ LeaderOne
    /\ PendingAuthority(A1)
    /\ Harness(Decision("reserve", 1, 2, 1, 1, TRUE))

ExecutedHarness ==
    /\ LeaderOne
    /\ ExecutedAuthority(A2)
    /\ Harness(Decision("execute", 2, 3, 1, 1, TRUE))

SelfExecutedHarness ==
    /\ LeaderOne
    /\ ExecutedAuthority(A1)
    /\ Harness(Decision("execute", 2, 3, 1, 1, TRUE))

TakeoverPendingHarness ==
    /\ LeaderTwoAfterTakeover
    /\ PendingAuthority(A2)
    /\ Harness(Decision("acquire", 2, 2, 2, 2, TRUE))

ConsecutionInit ==
    Init \/ FundedHarness \/ PendingHarness \/ SelfPendingHarness \/
    ExecutedHarness \/ SelfExecutedHarness \/ TakeoverPendingHarness

=============================================================================
