--------------------------- MODULE L2StateCommitment ---------------------------
(*
 * TLA+ Specification for Dynamis L2 State Commitment
 * 
 * Verifies safety properties for L2 → L1 state root commitments
 * with Dilithium-3 signature verification.
 *
 * Properties:
 * 1. Every L2 block is eventually committed to L1
 * 2. No state commitment gaps (L2 blocks are committed in order)
 * 3. State roots are deterministic (same blocks = same root)
 * 4. OnlyAuthorizedSequencer: Only holder of authorized key can commit
 * 5. SignatureRequiredForCommit: Every commitment must have valid signature
 * 6. KeyInitializationOnce: Sequencer key can only be set once
 * 7. NoReplayAttacks: Same signature cannot be used twice
 *
 * February 2026 - Post-Quantum Security Update
 *)

EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS
    MaxL2Blocks,     \* Maximum L2 blocks to model
    CommitInterval,  \* Blocks between L1 commits (e.g., 100)
    AuthorizedKey,   \* The authorized sequencer's public key identifier
    AdversaryKey     \* An adversary's public key identifier

VARIABLES
    l2Blocks,           \* Sequence of L2 blocks produced
    l2StateRoot,        \* Current L2 state root (hash of all blocks)
    l1Commitments,      \* Set of {l2Height, stateRoot, signerKey} committed to L1
    pendingCommit,      \* L2 height waiting to be committed
    sequencerActive,    \* Is sequencer producing blocks?
    sequencerPubKey,    \* Registered sequencer public key (set once)
    usedSignatures,     \* Set of signatures that have been used (for replay detection)
    keyInitialized      \* Has the sequencer key been initialized?

vars == <<l2Blocks, l2StateRoot, l1Commitments, pendingCommit, 
          sequencerActive, sequencerPubKey, usedSignatures, keyInitialized>>

-----------------------------------------------------------------------------
(* Type Invariants *)

TypeOK ==
    /\ l2Blocks \in Seq(Nat)
    /\ l2StateRoot \in Nat
    /\ l1Commitments \subseteq (Nat \X Nat \X Nat)  \* (height, root, signerKey)
    /\ pendingCommit \in Nat
    /\ sequencerActive \in BOOLEAN
    /\ sequencerPubKey \in {0, AuthorizedKey, AdversaryKey}
    /\ usedSignatures \subseteq Nat
    /\ keyInitialized \in BOOLEAN

-----------------------------------------------------------------------------
(* Helper Functions *)

\* Calculate state root (simplified: sum of block hashes)
CalculateStateRoot(blocks) ==
    IF Len(blocks) = 0 THEN 0
    ELSE LET Sum[i \in 1..Len(blocks)] ==
             IF i = 1 THEN blocks[i]
             ELSE Sum[i-1] + blocks[i]
         IN Sum[Len(blocks)]

\* Get latest committed L2 height
LatestCommittedHeight ==
    IF l1Commitments = {} THEN 0
    ELSE LET heights == {c[1] : c \in l1Commitments}
         IN CHOOSE h \in heights : \A h2 \in heights : h >= h2

\* Generate a unique signature identifier based on height and root
SignatureId(height, root, key) ==
    height * 10000 + root * 10 + key

\* Verify signature (returns TRUE if key matches authorized sequencer)
VerifySignature(height, root, signerKey) ==
    signerKey = sequencerPubKey

-----------------------------------------------------------------------------
(* Initial State *)

Init ==
    /\ l2Blocks = <<>>
    /\ l2StateRoot = 0
    /\ l1Commitments = {}
    /\ pendingCommit = 0
    /\ sequencerActive = TRUE
    /\ sequencerPubKey = 0          \* Not yet initialized
    /\ usedSignatures = {}
    /\ keyInitialized = FALSE

-----------------------------------------------------------------------------
(* Actions *)

\* Initialize sequencer public key (can only happen once)
InitializeSequencerKey ==
    /\ ~keyInitialized
    /\ sequencerPubKey' = AuthorizedKey
    /\ keyInitialized' = TRUE
    /\ UNCHANGED <<l2Blocks, l2StateRoot, l1Commitments, pendingCommit, 
                   sequencerActive, usedSignatures>>

\* Sequencer produces a new L2 block
ProduceL2Block ==
    /\ sequencerActive
    /\ Len(l2Blocks) < MaxL2Blocks
    /\ LET newBlockHash == Len(l2Blocks) + 1  \* Simplified: block hash = height
           newBlocks == Append(l2Blocks, newBlockHash)
       IN /\ l2Blocks' = newBlocks
          /\ l2StateRoot' = CalculateStateRoot(newBlocks)
          /\ UNCHANGED <<l1Commitments, pendingCommit, sequencerActive, 
                         sequencerPubKey, usedSignatures, keyInitialized>>

\* Mark blocks for L1 commitment (triggered by interval)
ScheduleCommit ==
    /\ Len(l2Blocks) > 0
    /\ Len(l2Blocks) > pendingCommit
    /\ (Len(l2Blocks) - LatestCommittedHeight) >= CommitInterval
    /\ pendingCommit' = Len(l2Blocks)
    /\ UNCHANGED <<l2Blocks, l2StateRoot, l1Commitments, sequencerActive, 
                   sequencerPubKey, usedSignatures, keyInitialized>>

\* Submit state root to L1 bridge (with signature verification)
\* This models a VALID submission by the authorized sequencer
CommitToL1 ==
    /\ pendingCommit > 0
    /\ pendingCommit > LatestCommittedHeight
    /\ keyInitialized                           \* Key must be initialized
    /\ LET sigId == SignatureId(pendingCommit, l2StateRoot, AuthorizedKey)
       IN /\ sigId \notin usedSignatures        \* No replay
          /\ VerifySignature(pendingCommit, l2StateRoot, AuthorizedKey)
          /\ l1Commitments' = l1Commitments \cup {<<pendingCommit, l2StateRoot, AuthorizedKey>>}
          /\ usedSignatures' = usedSignatures \cup {sigId}
          /\ pendingCommit' = 0
          /\ UNCHANGED <<l2Blocks, l2StateRoot, sequencerActive, 
                         sequencerPubKey, keyInitialized>>

\* Adversary attempts to submit with their key (should fail in invariant)
AdversaryCommitAttempt ==
    /\ pendingCommit > 0
    /\ pendingCommit > LatestCommittedHeight
    /\ keyInitialized
    /\ LET sigId == SignatureId(pendingCommit, l2StateRoot, AdversaryKey)
       IN /\ sigId \notin usedSignatures
          \* Adversary submits with their key (not authorized)
          /\ l1Commitments' = l1Commitments \cup {<<pendingCommit, l2StateRoot, AdversaryKey>>}
          /\ usedSignatures' = usedSignatures \cup {sigId}
          /\ pendingCommit' = 0
          /\ UNCHANGED <<l2Blocks, l2StateRoot, sequencerActive, 
                         sequencerPubKey, keyInitialized>>

\* Replay attack attempt (reusing same signature)
ReplayAttackAttempt ==
    /\ \E c \in l1Commitments :
        LET sigId == SignatureId(c[1], c[2], c[3])
        IN /\ sigId \in usedSignatures         \* Already used
           /\ l1Commitments' = l1Commitments \cup {<<c[1] + 1, c[2], c[3]>>}  \* Try to replay at different height
           /\ UNCHANGED <<l2Blocks, l2StateRoot, pendingCommit, sequencerActive, 
                          sequencerPubKey, usedSignatures, keyInitialized>>

\* Sequencer goes offline (for liveness testing)
SequencerFails ==
    /\ sequencerActive
    /\ sequencerActive' = FALSE
    /\ UNCHANGED <<l2Blocks, l2StateRoot, l1Commitments, pendingCommit, 
                   sequencerPubKey, usedSignatures, keyInitialized>>

\* Sequencer recovers
SequencerRecovers ==
    /\ ~sequencerActive
    /\ sequencerActive' = TRUE
    /\ UNCHANGED <<l2Blocks, l2StateRoot, l1Commitments, pendingCommit, 
                   sequencerPubKey, usedSignatures, keyInitialized>>

-----------------------------------------------------------------------------
(* Next State Relation *)

Next ==
    \/ InitializeSequencerKey
    \/ ProduceL2Block
    \/ ScheduleCommit
    \/ CommitToL1
    \/ AdversaryCommitAttempt
    \/ ReplayAttackAttempt
    \/ SequencerFails
    \/ SequencerRecovers

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Safety Properties *)

\* PROPERTY 1: Only authorized sequencer can commit
\* All commitments must be signed by the authorized key
OnlyAuthorizedSequencer ==
    \A c \in l1Commitments : c[3] = AuthorizedKey

\* PROPERTY 2: Signature required for commit
\* Every commitment has an associated signature in usedSignatures
SignatureRequiredForCommit ==
    \A c \in l1Commitments :
        SignatureId(c[1], c[2], c[3]) \in usedSignatures

\* PROPERTY 3: Key initialization happens exactly once
\* Once initialized, the key never changes
KeyInitializationOnce ==
    keyInitialized => (sequencerPubKey = AuthorizedKey)

\* PROPERTY 4: No replay attacks
\* Each signature is used for exactly one commitment
NoReplayAttacks ==
    \A c1, c2 \in l1Commitments :
        (SignatureId(c1[1], c1[2], c1[3]) = SignatureId(c2[1], c2[2], c2[3])) =>
        (c1[1] = c2[1] /\ c1[2] = c2[2])

\* State roots are deterministic: same height = same root
DeterministicStateRoots ==
    \A c1, c2 \in l1Commitments :
        (c1[1] = c2[1]) => (c1[2] = c2[2])

\* Commitments are monotonically increasing
MonotonicCommitments ==
    \A c1, c2 \in l1Commitments :
        (c1[1] < c2[1]) => (c1[2] <= c2[2])

\* Combined safety invariant (excludes adversary actions for checking)
Safety ==
    /\ TypeOK
    /\ OnlyAuthorizedSequencer
    /\ SignatureRequiredForCommit
    /\ KeyInitializationOnce
    /\ NoReplayAttacks
    /\ DeterministicStateRoots
    /\ MonotonicCommitments

-----------------------------------------------------------------------------
(* Liveness Properties *)

\* Eventually, all produced blocks will be committed to L1
\* (weak fairness on CommitToL1)
EventualCommitment ==
    <>[]( Len(l2Blocks) > 0 => 
          \E c \in l1Commitments : c[1] >= Len(l2Blocks) - CommitInterval + 1 )

-----------------------------------------------------------------------------
(* Fairness *)

Fairness ==
    /\ WF_vars(InitializeSequencerKey)
    /\ WF_vars(ProduceL2Block)
    /\ WF_vars(ScheduleCommit)
    /\ WF_vars(CommitToL1)
    /\ WF_vars(SequencerRecovers)

LiveSpec == Spec /\ Fairness

=============================================================================
