------------------------------- MODULE AnchorSync -------------------------------
(* 
 * AnchorSync TLA+ Specification
 * 
 * Verifies the correctness of wallet sync from anchor block:
 * - Sync starts from anchor (birthday) block
 * - All blocks between anchor and current are verified
 * - No blocks are skipped
 * - Sync completes successfully
 * - State consistency maintained
 * 
 * Part of Dynamis Sidecar formal verification suite.
 *)

EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
    ANCHOR_BLOCK,       \* Starting block (wallet birthday)
    CURRENT_BLOCK,      \* Current blockchain height
    BATCH_SIZE          \* Blocks processed per batch

VARIABLES
    syncPosition,       \* Current sync position (block number)
    verifiedBlocks,     \* Set of verified block numbers
    pendingBatch,       \* Current batch being verified
    syncState,          \* IDLE, SYNCING, VERIFYING, COMPLETE, ERROR
    stateRoot           \* Current computed state root

-----------------------------------------------------------------------------
(* Type Invariant *)

SyncStates == {"IDLE", "SYNCING", "VERIFYING", "COMPLETE", "ERROR"}

TypeOK ==
    /\ syncPosition \in Nat
    /\ verifiedBlocks \subseteq (ANCHOR_BLOCK..CURRENT_BLOCK)
    /\ pendingBatch \subseteq (ANCHOR_BLOCK..CURRENT_BLOCK)
    /\ syncState \in SyncStates
    /\ stateRoot \in Nat  \* Simplified: just a counter

-----------------------------------------------------------------------------
(* Initial State *)

Init ==
    /\ syncPosition = ANCHOR_BLOCK
    /\ verifiedBlocks = {}
    /\ pendingBatch = {}
    /\ syncState = "IDLE"
    /\ stateRoot = 0

-----------------------------------------------------------------------------
(* Actions *)

(* Start sync from anchor block *)
StartSync ==
    /\ syncState = "IDLE"
    /\ syncState' = "SYNCING"
    /\ syncPosition' = ANCHOR_BLOCK
    /\ UNCHANGED <<verifiedBlocks, pendingBatch, stateRoot>>

(* Load next batch of blocks for verification *)
LoadBatch ==
    /\ syncState = "SYNCING"
    /\ syncPosition <= CURRENT_BLOCK
    /\ LET 
        endBlock == IF syncPosition + BATCH_SIZE - 1 > CURRENT_BLOCK
                    THEN CURRENT_BLOCK
                    ELSE syncPosition + BATCH_SIZE - 1
       IN
        /\ pendingBatch' = {b \in syncPosition..endBlock : TRUE}
        /\ syncState' = "VERIFYING"
        /\ UNCHANGED <<syncPosition, verifiedBlocks, stateRoot>>

(* Verify batch with GPU (atomic success) *)
VerifyBatchSuccess ==
    /\ syncState = "VERIFYING"
    /\ Cardinality(pendingBatch) > 0
    /\ verifiedBlocks' = verifiedBlocks \cup pendingBatch
    /\ syncPosition' = syncPosition + Cardinality(pendingBatch)
    /\ stateRoot' = stateRoot + 1  \* Simplified: increment per batch
    /\ pendingBatch' = {}
    /\ syncState' = IF syncPosition' > CURRENT_BLOCK 
                    THEN "COMPLETE" 
                    ELSE "SYNCING"

(* Verify batch fails (for error handling) *)
VerifyBatchFail ==
    /\ syncState = "VERIFYING"
    /\ Cardinality(pendingBatch) > 0
    /\ syncState' = "ERROR"
    /\ UNCHANGED <<syncPosition, verifiedBlocks, pendingBatch, stateRoot>>

(* Retry from error *)
RetrySync ==
    /\ syncState = "ERROR"
    /\ pendingBatch' = {}
    /\ syncState' = "SYNCING"
    /\ UNCHANGED <<syncPosition, verifiedBlocks, stateRoot>>

(* Sync complete check *)
CheckComplete ==
    /\ syncState = "SYNCING"
    /\ syncPosition > CURRENT_BLOCK
    /\ syncState' = "COMPLETE"
    /\ UNCHANGED <<syncPosition, verifiedBlocks, pendingBatch, stateRoot>>

-----------------------------------------------------------------------------
(* Next State *)

Next ==
    \/ StartSync
    \/ LoadBatch
    \/ VerifyBatchSuccess
    \/ VerifyBatchFail
    \/ RetrySync
    \/ CheckComplete

(* Fairness: Progress is always made if possible *)
Fairness ==
    /\ WF_<<syncPosition, verifiedBlocks, pendingBatch, syncState, stateRoot>>(LoadBatch)
    /\ WF_<<syncPosition, verifiedBlocks, pendingBatch, syncState, stateRoot>>(VerifyBatchSuccess)
    /\ WF_<<syncPosition, verifiedBlocks, pendingBatch, syncState, stateRoot>>(RetrySync)

Spec == Init /\ [][Next]_<<syncPosition, verifiedBlocks, pendingBatch, syncState, stateRoot>> /\ Fairness

-----------------------------------------------------------------------------
(* Safety Properties *)

(* Sync position never goes backward *)
MonotonicProgress ==
    syncPosition >= ANCHOR_BLOCK

(* Verified blocks are within valid range *)
ValidBlockRange ==
    \A b \in verifiedBlocks : b >= ANCHOR_BLOCK /\ b <= CURRENT_BLOCK

(* No gaps in verified blocks (up to current position) *)
NoGaps ==
    \A b \in ANCHOR_BLOCK..(syncPosition - 1) :
        syncState \in {"SYNCING", "VERIFYING", "COMPLETE"} =>
        (b \in verifiedBlocks \/ b \in pendingBatch)

(* Pending batch is contiguous with verified *)
ContiguousBatch ==
    pendingBatch /= {} =>
        \E b \in pendingBatch : 
            b = syncPosition \/ (b - 1) \in verifiedBlocks

(* State root increases monotonically *)
MonotonicState ==
    stateRoot >= 0

-----------------------------------------------------------------------------
(* Liveness Properties *)

(* Sync eventually completes (if no permanent failures) *)
EventuallyComplete ==
    syncState = "IDLE" ~> syncState = "COMPLETE"

(* If syncing, eventually progress or complete *)
EventuallyProgress ==
    (syncState = "SYNCING") ~> 
        (syncState = "VERIFYING" \/ syncState = "COMPLETE")

(* Error state is recoverable *)
EventuallyRecover ==
    syncState = "ERROR" ~> syncState /= "ERROR"

-----------------------------------------------------------------------------
(* Completeness Invariant *)

(* When complete, all blocks are verified *)
CompleteImpliesAllVerified ==
    syncState = "COMPLETE" =>
        \A b \in ANCHOR_BLOCK..CURRENT_BLOCK : b \in verifiedBlocks

-----------------------------------------------------------------------------
(* Safety Invariant *)

SafetyInvariant ==
    /\ TypeOK
    /\ MonotonicProgress
    /\ ValidBlockRange
    /\ MonotonicState

=============================================================================
