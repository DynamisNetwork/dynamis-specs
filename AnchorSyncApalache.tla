------------------------------- MODULE AnchorSyncApalache -------------------------------
(* 
 * AnchorSync - APALACHE Compatible
 * With type annotations for symbolic model checking
 *)

EXTENDS Naturals, Sequences, FiniteSets, TLC

\* Hardcoded constants
ANCHOR_BLOCK == 1
CURRENT_BLOCK == 10
BATCH_SIZE == 3

VARIABLES
    \* @type: Int;
    syncPosition,
    \* @type: Set(Int);
    verifiedBlocks,
    \* @type: Set(Int);
    pendingBatch,
    \* @type: Str;
    syncState,
    \* @type: Int;
    stateRoot

vars == <<syncPosition, verifiedBlocks, pendingBatch, syncState, stateRoot>>

-----------------------------------------------------------------------------
(* TYPE INVARIANT *)

SyncStates == {"IDLE", "SYNCING", "VERIFYING", "COMPLETE", "ERROR"}

TypeOK ==
    /\ syncPosition >= 0
    /\ syncState \in SyncStates
    /\ stateRoot >= 0

-----------------------------------------------------------------------------
(* INITIAL STATE *)

Init ==
    /\ syncPosition = ANCHOR_BLOCK
    /\ verifiedBlocks = {}
    /\ pendingBatch = {}
    /\ syncState = "IDLE"
    /\ stateRoot = 0

-----------------------------------------------------------------------------
(* ACTIONS *)

StartSync ==
    /\ syncState = "IDLE"
    /\ syncState' = "SYNCING"
    /\ syncPosition' = ANCHOR_BLOCK
    /\ UNCHANGED <<verifiedBlocks, pendingBatch, stateRoot>>

LoadBatch ==
    /\ syncState = "SYNCING"
    /\ syncPosition <= CURRENT_BLOCK
    /\ LET 
        endBlock == IF syncPosition + BATCH_SIZE - 1 > CURRENT_BLOCK
                    THEN CURRENT_BLOCK
                    ELSE syncPosition + BATCH_SIZE - 1
       IN
        /\ pendingBatch' = {b \in ANCHOR_BLOCK..CURRENT_BLOCK : b >= syncPosition /\ b <= endBlock}
        /\ syncState' = "VERIFYING"
        /\ UNCHANGED <<syncPosition, verifiedBlocks, stateRoot>>

VerifyBatchSuccess ==
    /\ syncState = "VERIFYING"
    /\ Cardinality(pendingBatch) > 0
    /\ verifiedBlocks' = verifiedBlocks \cup pendingBatch
    /\ syncPosition' = syncPosition + Cardinality(pendingBatch)
    /\ stateRoot' = stateRoot + 1
    /\ pendingBatch' = {}
    /\ syncState' = IF syncPosition' > CURRENT_BLOCK 
                    THEN "COMPLETE" 
                    ELSE "SYNCING"

VerifyBatchFail ==
    /\ syncState = "VERIFYING"
    /\ Cardinality(pendingBatch) > 0
    /\ syncState' = "ERROR"
    /\ UNCHANGED <<syncPosition, verifiedBlocks, pendingBatch, stateRoot>>

RetrySync ==
    /\ syncState = "ERROR"
    /\ pendingBatch' = {}
    /\ syncState' = "SYNCING"
    /\ UNCHANGED <<syncPosition, verifiedBlocks, stateRoot>>

CheckComplete ==
    /\ syncState = "SYNCING"
    /\ syncPosition > CURRENT_BLOCK
    /\ syncState' = "COMPLETE"
    /\ UNCHANGED <<syncPosition, verifiedBlocks, pendingBatch, stateRoot>>

-----------------------------------------------------------------------------
(* NEXT STATE *)

Next ==
    \/ StartSync
    \/ LoadBatch
    \/ VerifyBatchSuccess
    \/ VerifyBatchFail
    \/ RetrySync
    \/ CheckComplete
    \/ UNCHANGED vars

-----------------------------------------------------------------------------
(* SAFETY PROPERTIES *)

MonotonicProgress ==
    syncPosition >= ANCHOR_BLOCK

MonotonicState ==
    stateRoot >= 0

-----------------------------------------------------------------------------
Spec == Init /\ [][Next]_vars

=============================================================================
