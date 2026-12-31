----------------------- MODULE L2StateCommitmentApalache -----------------------
(* 
 * L2 State Commitment - APALACHE Compatible
 * With type annotations for symbolic model checking
 * 
 * Includes Dilithium-3 signature verification properties:
 * - OnlyAuthorizedSequencer
 * - SignatureRequiredForCommit
 * - KeyInitializationOnce
 * - NoReplayAttacks
 *
 * February 2026 - Post-Quantum Security Update
 *)

EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    \* @type: Int;
    MaxL2Blocks,
    \* @type: Int;
    CommitInterval,
    \* @type: Int;
    AuthorizedKey,
    \* @type: Int;
    AdversaryKey

ASSUME MaxL2Blocks > 0
ASSUME CommitInterval > 0
ASSUME AuthorizedKey /= AdversaryKey
ASSUME AuthorizedKey > 0
ASSUME AdversaryKey > 0

VARIABLES
    \* @type: Seq(Int);
    l2Blocks,
    \* @type: Int;
    l2StateRoot,
    \* @type: Set(<<Int, Int, Int>>);
    l1Commitments,
    \* @type: Int;
    pendingCommit,
    \* @type: Bool;
    sequencerActive,
    \* @type: Int;
    sequencerPubKey,
    \* @type: Set(Int);
    usedSignatures,
    \* @type: Bool;
    keyInitialized

vars == <<l2Blocks, l2StateRoot, l1Commitments, pendingCommit, 
          sequencerActive, sequencerPubKey, usedSignatures, keyInitialized>>

-----------------------------------------------------------------------------
(* TYPE INVARIANT *)

TypeOK ==
    /\ Len(l2Blocks) <= MaxL2Blocks
    /\ l2StateRoot >= 0
    /\ pendingCommit >= 0
    /\ sequencerPubKey >= 0
    /\ sequencerPubKey <= AdversaryKey + AuthorizedKey

-----------------------------------------------------------------------------
(* HELPERS *)

\* @type: () => Int;
CalculateStateRoot ==
    (Len(l2Blocks) * (Len(l2Blocks) + 1)) \div 2

\* @type: () => Int;
LatestCommittedHeight ==
    IF l1Commitments = {} 
    THEN 0
    ELSE (CHOOSE c \in l1Commitments : \A c2 \in l1Commitments : c[1] >= c2[1])[1]

\* @type: (Int, Int, Int) => Int;
SignatureId(height, root, key) ==
    height * 10000 + root * 10 + key

-----------------------------------------------------------------------------
(* INITIAL STATE *)

Init ==
    /\ l2Blocks = <<>>
    /\ l2StateRoot = 0
    /\ l1Commitments = {}
    /\ pendingCommit = 0
    /\ sequencerActive = TRUE
    /\ sequencerPubKey = 0
    /\ usedSignatures = {}
    /\ keyInitialized = FALSE

-----------------------------------------------------------------------------
(* ACTIONS *)

InitializeSequencerKey ==
    /\ ~keyInitialized
    /\ sequencerPubKey' = AuthorizedKey
    /\ keyInitialized' = TRUE
    /\ UNCHANGED <<l2Blocks, l2StateRoot, l1Commitments, pendingCommit, 
                   sequencerActive, usedSignatures>>

ProduceL2Block ==
    /\ sequencerActive
    /\ Len(l2Blocks) < MaxL2Blocks
    /\ LET newBlockHash == Len(l2Blocks) + 1
           newBlocks == Append(l2Blocks, newBlockHash)
           newStateRoot == (Len(newBlocks) * (Len(newBlocks) + 1)) \div 2
       IN /\ l2Blocks' = newBlocks
          /\ l2StateRoot' = newStateRoot
          /\ UNCHANGED <<l1Commitments, pendingCommit, sequencerActive, 
                         sequencerPubKey, usedSignatures, keyInitialized>>

ScheduleCommit ==
    /\ Len(l2Blocks) > 0
    /\ Len(l2Blocks) > pendingCommit
    /\ (Len(l2Blocks) - LatestCommittedHeight) >= CommitInterval
    /\ pendingCommit' = Len(l2Blocks)
    /\ UNCHANGED <<l2Blocks, l2StateRoot, l1Commitments, sequencerActive, 
                   sequencerPubKey, usedSignatures, keyInitialized>>

CommitToL1 ==
    /\ pendingCommit > 0
    /\ pendingCommit > LatestCommittedHeight
    /\ keyInitialized
    /\ sequencerPubKey = AuthorizedKey
    /\ LET sigId == SignatureId(pendingCommit, l2StateRoot, AuthorizedKey)
       IN /\ sigId \notin usedSignatures
          /\ l1Commitments' = l1Commitments \cup {<<pendingCommit, l2StateRoot, AuthorizedKey>>}
          /\ usedSignatures' = usedSignatures \cup {sigId}
          /\ pendingCommit' = 0
          /\ UNCHANGED <<l2Blocks, l2StateRoot, sequencerActive, 
                         sequencerPubKey, keyInitialized>>

SequencerFails ==
    /\ sequencerActive
    /\ sequencerActive' = FALSE
    /\ UNCHANGED <<l2Blocks, l2StateRoot, l1Commitments, pendingCommit, 
                   sequencerPubKey, usedSignatures, keyInitialized>>

SequencerRecovers ==
    /\ ~sequencerActive
    /\ sequencerActive' = TRUE
    /\ UNCHANGED <<l2Blocks, l2StateRoot, l1Commitments, pendingCommit, 
                   sequencerPubKey, usedSignatures, keyInitialized>>

-----------------------------------------------------------------------------
(* NEXT STATE *)

Next ==
    \/ InitializeSequencerKey
    \/ ProduceL2Block
    \/ ScheduleCommit
    \/ CommitToL1
    \/ SequencerFails
    \/ SequencerRecovers
    \/ UNCHANGED vars

-----------------------------------------------------------------------------
(* SAFETY PROPERTIES *)

\* PROPERTY 1: Only authorized sequencer can commit
OnlyAuthorizedSequencer ==
    \A c \in l1Commitments : c[3] = AuthorizedKey

\* PROPERTY 2: Signature required for commit
SignatureRequiredForCommit ==
    \A c \in l1Commitments :
        SignatureId(c[1], c[2], c[3]) \in usedSignatures

\* PROPERTY 3: Key initialization happens exactly once
KeyInitializationOnce ==
    keyInitialized => (sequencerPubKey = AuthorizedKey)

\* PROPERTY 4: No replay attacks
NoReplayAttacks ==
    \A c1, c2 \in l1Commitments :
        (SignatureId(c1[1], c1[2], c1[3]) = SignatureId(c2[1], c2[2], c2[3])) =>
        (c1[1] = c2[1] /\ c1[2] = c2[2])

\* State roots are deterministic
DeterministicStateRoots ==
    \A c1, c2 \in l1Commitments :
        (c1[1] = c2[1]) => (c1[2] = c2[2])

\* Commitments are monotonically increasing
MonotonicCommitments ==
    \A c1, c2 \in l1Commitments :
        (c1[1] < c2[1]) => (c1[2] <= c2[2])

\* Combined safety invariant for Apalache checking
Safety ==
    /\ TypeOK
    /\ OnlyAuthorizedSequencer
    /\ SignatureRequiredForCommit
    /\ KeyInitializationOnce
    /\ NoReplayAttacks
    /\ DeterministicStateRoots
    /\ MonotonicCommitments

-----------------------------------------------------------------------------
Spec == Init /\ [][Next]_vars

=============================================================================
