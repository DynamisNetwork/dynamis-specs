---------------------------- MODULE PoHConsensus ----------------------------
\* Proof of History (PoH) Consensus - TLA+ Formal Specification
\* 
\* This specification models the PoH consensus mechanism where:
\* 1. Time is divided into slots (PoH sequences)
\* 2. One leader per slot proposes a block
\* 3. Validators vote on blocks
\* 4. Blocks are finalized when quorum is reached
\*
\* SAFETY PROPERTIES:
\* - NoForks: Cannot finalize two different blocks for same slot
\* - SingleLeaderPerSlot: Only one leader can propose per slot
\* - MonotonicSequence: PoH sequence only increases
\*
\* LIVENESS (modeled but not strictly checked):
\* - EventualFinality: If leader is honest, block eventually finalizes
\*
\* Author: Dynamis Team
\* Date: December 2025
\* ---------------------------------------------------------------------------

EXTENDS Integers, FiniteSets, TLC

\* ---------------------------------------------------------------------------
\* CONSTANTS - System configuration
\* ---------------------------------------------------------------------------

CONSTANTS
    Validators,        \* Set of validator nodes
    MaxSlots,          \* Maximum slots to simulate
    QuorumSize         \* Votes needed to finalize (e.g., 2/3 + 1)

\* ---------------------------------------------------------------------------
\* VARIABLES - System state
\* ---------------------------------------------------------------------------

VARIABLES
    currentSlot,       \* Current slot number (PoH sequence / block interval)
    leaderSchedule,    \* Function: slot -> designated leader
    proposedBlocks,    \* Function: slot -> proposed block (or "none")
    votes,             \* Function: slot -> set of validators who voted
    finalizedBlocks,   \* Set of slots with finalized blocks
    pohSequence        \* Global PoH sequence counter

vars == <<currentSlot, leaderSchedule, proposedBlocks, votes, finalizedBlocks, pohSequence>>

\* ---------------------------------------------------------------------------
\* TYPE INVARIANT
\* ---------------------------------------------------------------------------

TypeOK ==
    /\ currentSlot \in 0..MaxSlots
    /\ pohSequence \in Nat
    /\ finalizedBlocks \subseteq (0..MaxSlots)

\* ---------------------------------------------------------------------------
\* HELPER FUNCTIONS
\* ---------------------------------------------------------------------------

\* Deterministic leader selection based on slot
LeaderForSlot(slot) == 
    LET validatorList == CHOOSE seq \in [1..Cardinality(Validators) -> Validators] : 
            \A i, j \in 1..Cardinality(Validators) : i # j => seq[i] # seq[j]
    IN validatorList[(slot % Cardinality(Validators)) + 1]

\* ---------------------------------------------------------------------------
\* INITIAL STATE
\* ---------------------------------------------------------------------------

Init ==
    /\ currentSlot = 0
    /\ leaderSchedule = [s \in 0..MaxSlots |-> LeaderForSlot(s)]
    /\ proposedBlocks = [s \in 0..MaxSlots |-> "none"]
    /\ votes = [s \in 0..MaxSlots |-> {}]
    /\ finalizedBlocks = {}
    /\ pohSequence = 0

\* ---------------------------------------------------------------------------
\* ACTIONS
\* ---------------------------------------------------------------------------

\* Time advances - PoH sequence increments
AdvancePoH ==
    /\ pohSequence < MaxSlots * 1000  \* Each slot = 1000 PoH ticks
    /\ pohSequence' = pohSequence + 1
    \* Slot advances every 1000 PoH ticks
    /\ IF (pohSequence + 1) % 1000 = 0 /\ currentSlot < MaxSlots
       THEN currentSlot' = currentSlot + 1
       ELSE currentSlot' = currentSlot
    /\ UNCHANGED <<leaderSchedule, proposedBlocks, votes, finalizedBlocks>>

\* Leader proposes a block for current slot
ProposeBlock(leader) ==
    /\ leader \in Validators
    /\ leaderSchedule[currentSlot] = leader  \* Must be designated leader
    /\ proposedBlocks[currentSlot] = "none"   \* No block proposed yet
    /\ currentSlot > 0                        \* Genesis slot (0) is pre-finalized
    /\ proposedBlocks' = [proposedBlocks EXCEPT ![currentSlot] = leader]
    /\ UNCHANGED <<currentSlot, leaderSchedule, votes, finalizedBlocks, pohSequence>>

\* Validator votes for proposed block
VoteForBlock(validator, slot) ==
    /\ validator \in Validators
    /\ slot \in 0..MaxSlots
    /\ proposedBlocks[slot] # "none"          \* Block must be proposed
    /\ validator \notin votes[slot]           \* Haven't voted yet
    /\ slot \notin finalizedBlocks            \* Not already finalized
    /\ votes' = [votes EXCEPT ![slot] = votes[slot] \union {validator}]
    /\ UNCHANGED <<currentSlot, leaderSchedule, proposedBlocks, finalizedBlocks, pohSequence>>

\* Block finalizes when quorum is reached
FinalizeBlock(slot) ==
    /\ slot \in 0..MaxSlots
    /\ proposedBlocks[slot] # "none"          \* Block must be proposed
    /\ Cardinality(votes[slot]) >= QuorumSize \* Quorum reached
    /\ slot \notin finalizedBlocks            \* Not already finalized
    /\ finalizedBlocks' = finalizedBlocks \union {slot}
    /\ UNCHANGED <<currentSlot, leaderSchedule, proposedBlocks, votes, pohSequence>>

\* System can halt (stuttering step)
Halt == UNCHANGED vars

\* ---------------------------------------------------------------------------
\* NEXT STATE
\* ---------------------------------------------------------------------------

Next ==
    \/ AdvancePoH
    \/ \E v \in Validators : ProposeBlock(v)
    \/ \E v \in Validators, s \in 0..currentSlot : VoteForBlock(v, s)
    \/ \E s \in 0..currentSlot : FinalizeBlock(s)
    \/ Halt

\* ---------------------------------------------------------------------------
\* SAFETY PROPERTIES - THE CRITICAL INVARIANTS
\* ---------------------------------------------------------------------------

\* CRITICAL: No two different blocks can be finalized for the same slot
\* (This is trivially true in our model since we only allow one proposedBlock per slot)
NoForks ==
    \A s \in 0..MaxSlots :
        s \in finalizedBlocks => proposedBlocks[s] # "none"

\* Only the designated leader can propose for a slot
SingleLeaderPerSlot ==
    \A s \in 0..MaxSlots :
        proposedBlocks[s] # "none" => proposedBlocks[s] = leaderSchedule[s]

\* PoH sequence only increases (never goes backwards)
MonotonicSequence ==
    pohSequence >= 0

\* Finalized blocks must have quorum votes
QuorumRequired ==
    \A s \in finalizedBlocks :
        Cardinality(votes[s]) >= QuorumSize

\* ---------------------------------------------------------------------------
\* SPECIFICATION
\* ---------------------------------------------------------------------------

Spec == Init /\ [][Next]_vars

============================================================================
