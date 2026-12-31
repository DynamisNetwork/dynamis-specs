-------------------------- MODULE StorageProofs --------------------------
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS 
    MaxHotCapacity,     \* Maximum size of Hot Tier (RAM)
    MaxQueueSize        \* Limit of simulated operations for finite model checking

VARIABLES 
    hotStore,           \* Sequence of Block IDs in RAM
    coldStore,          \* Set of Block IDs in Disk
    persistenceQueue,   \* Set of Block IDs pending persistence
    nextBlockId,        \* Next ID to mint
    lostBlocks          \* Set of blocks confirmed lost (Audit)

Vars == <<hotStore, coldStore, persistenceQueue, nextBlockId, lostBlocks>>

-------------------------------------------------------------------------

\* Initial State
Init ==
    /\ hotStore = <<>>
    /\ coldStore = {}
    /\ persistenceQueue = {}
    /\ nextBlockId = 1
    /\ lostBlocks = {}

\* Helpers
Range(s) == { s[i] : i \in DOMAIN s }

\* Action: Ingest a new block
\* Adds to Hot Tier immediately. Adds to Persistence Queue (Fire-and-forget).
Ingest ==
    /\ nextBlockId <= MaxQueueSize
    /\ hotStore' = Append(hotStore, nextBlockId)
    /\ persistenceQueue' = persistenceQueue \cup {nextBlockId}
    /\ nextBlockId' = nextBlockId + 1
    /\ UNCHANGED <<coldStore, lostBlocks>>

\* Action: Async Persistence completes for a block
Persist ==
    \E b \in persistenceQueue :
        /\ coldStore' = coldStore \cup {b}
        /\ persistenceQueue' = persistenceQueue \ {b}
        /\ UNCHANGED <<hotStore, nextBlockId, lostBlocks>>

\* Action: Eviction (Hybrid Logic)
\* If Hot Tier exceeds capacity, remove the oldest block (Head).
Evict ==
    /\ Len(hotStore) > MaxHotCapacity
    /\ LET oldBlock == Head(hotStore) IN
       /\ hotStore' = Tail(hotStore)
       \* If block is evicted from RAM but NOT in Disk, it is LOST.
       /\ lostBlocks' = IF oldBlock \notin coldStore 
                        THEN lostBlocks \cup {oldBlock}
                        ELSE lostBlocks
    /\ UNCHANGED <<coldStore, persistenceQueue, nextBlockId>>

\* Transitions
Next ==
    \/ Ingest
    \/ Persist
    \/ Evict

-------------------------------------------------------------------------

\* INVARIANTS

\* 1. No Data Loss: A block generated must exist in Hot or Cold store (unless we purposefully dropped it, which we shouldn't).
\* Strictly: If b < nextBlockId, b must be in Hot or Cold.
DataSafety == 
    \A b \in 1..(nextBlockId-1) : 
        (b \in Range(hotStore) \/ b \in coldStore)

\* 2. Explicit Lost Block check (easier for model checker to report)
NoLostBlocks == (lostBlocks = {})

=============================================================================
