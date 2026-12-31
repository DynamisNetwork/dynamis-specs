--------------------------- MODULE PeregrineBftSafety ---------------------------
EXTENDS Naturals, FiniteSets

CONSTANTS
    Honest,
    ByzantineCount,
    Blocks,
    MaxRound,
    Quorum,
    DurableVoteLock,
    EpochReconfigEnabled,
    EnforceBoundaryQC,
    RetainContinuingLocks,
    EnforceChurnBound

VARIABLES
    prepareVotes,
    prepareQCs,
    commitVotes,
    timeoutVotes,
    timeoutCerts,
    finalized,
    lastPrepareRound,
    lastCommitRound,
    lockedRound,
    lockedBlock,
    epoch1Votes,
    finalizedEpoch1

vars == <<prepareVotes, prepareQCs, commitVotes, timeoutVotes, timeoutCerts,
          finalized, lastPrepareRound, lastCommitRound, lockedRound, lockedBlock,
          epoch1Votes, finalizedEpoch1>>

epoch0Vars == <<prepareVotes, prepareQCs, commitVotes, timeoutVotes, timeoutCerts,
                finalized, lastPrepareRound, lastCommitRound, lockedRound, lockedBlock>>

Rounds == 1..MaxRound
NONE == "NONE"
Epoch1Blocks == {"c1", "c2"}

\* Epoch-1 honest validator sets induced by boundary blocks b1 / b2 (single-validator rotation
\* from V_0 = {v1, v2, v3, byz}: b1 rotates v3 -> v5, b2 rotates v1 -> v6; churn = 1 <= floor(4/3)).
HonestEpoch1(b) ==
    IF b = "b1" THEN {"v1", "v2", "v5"}
    ELSE {"v2", "v3", "v6"}

AllHonestEpoch1 == {"v1", "v2", "v3", "v5", "v6"}

\* Continuing honest validators present in V_0 \cap V_1(b).
ContinuingHonest == Honest \cap AllHonestEpoch1

\* Under EnforceChurnBound=TRUE, <= floor(|V_0|/3) = 1 validator rotates per epoch so V_1
\* retains at most f_1 = 1 Byzantine validator. Violating the 1/3 churn bound allows 2 Byzantine
\* validators in V_1, breaking V_1 quorum intersection.
ByzantineCountEpoch1 == IF EnforceChurnBound THEN ByzantineCount ELSE ByzantineCount + 1
QuorumEpoch1 == Quorum

Max(a, b) == IF a >= b THEN a ELSE b

Init ==
    /\ prepareVotes = {}
    /\ prepareQCs = {}
    /\ commitVotes = {}
    /\ timeoutVotes = {}
    /\ timeoutCerts = {}
    /\ finalized = {}
    /\ lastPrepareRound = [v \in Honest |-> 0]
    /\ lastCommitRound = [v \in Honest |-> 0]
    /\ lockedRound = [v \in Honest |-> 0]
    /\ lockedBlock = [v \in Honest |-> NONE]
    /\ epoch1Votes = {}
    /\ finalizedEpoch1 = {}

CanUnlock(v, r, b) ==
    \/ lockedBlock[v] = NONE
    \/ lockedBlock[v] = b
    \/ \E rq \in Rounds :
        /\ rq > lockedRound[v]
        /\ rq < r
        /\ <<rq, b>> \in prepareQCs

HonestPrepare(v, r, b) ==
    /\ v \in Honest
    /\ r \in Rounds
    /\ b \in Blocks
    /\ (r = 1 \/ (r - 1) \in timeoutCerts)
    /\ r > lastPrepareRound[v]
    /\ CanUnlock(v, r, b)
    /\ prepareVotes' = prepareVotes \cup {<<v, r, b>>}
    /\ lastPrepareRound' = [lastPrepareRound EXCEPT ![v] = r]
    /\ UNCHANGED <<prepareQCs, commitVotes, timeoutVotes, timeoutCerts, finalized,
                   lastCommitRound, lockedRound, lockedBlock, epoch1Votes, finalizedEpoch1>>

\* View-change timeout vote: durably advances lastPrepareRound >= r so validator cannot
\* emit a late Prepare vote for the abandoned round after restart.
HonestTimeout(v, r) ==
    /\ v \in Honest
    /\ r \in Rounds
    /\ (r = 1 \/ (r - 1) \in timeoutCerts)
    /\ r >= lastPrepareRound[v]
    /\ <<v, r>> \notin timeoutVotes
    /\ timeoutVotes' = timeoutVotes \cup {<<v, r>>}
    /\ lastPrepareRound' = [lastPrepareRound EXCEPT ![v] = Max(@, r)]
    /\ UNCHANGED <<prepareVotes, prepareQCs, commitVotes, timeoutCerts, finalized,
                   lastCommitRound, lockedRound, lockedBlock, epoch1Votes, finalizedEpoch1>>

FormTimeoutCert(r) ==
    /\ r \in Rounds
    /\ r \notin timeoutCerts
    /\ Cardinality({v \in Honest : <<v, r>> \in timeoutVotes}) + ByzantineCount >= Quorum
    /\ timeoutCerts' = timeoutCerts \cup {r}
    /\ UNCHANGED <<prepareVotes, prepareQCs, commitVotes, timeoutVotes, finalized,
                   lastPrepareRound, lastCommitRound, lockedRound, lockedBlock,
                   epoch1Votes, finalizedEpoch1>>

\* Worst-case omnipotent Byzantine adversary: Byzantine validators may equivocate
\* simultaneously for every (r, b), contributing ByzantineCount votes to any quorum.
FormPrepareQC(r, b) ==
    /\ r \in Rounds
    /\ b \in Blocks
    /\ <<r, b>> \notin prepareQCs
    /\ Cardinality({v \in Honest : <<v, r, b>> \in prepareVotes}) + ByzantineCount >= Quorum
    /\ prepareQCs' = prepareQCs \cup {<<r, b>>}
    /\ UNCHANGED <<prepareVotes, commitVotes, timeoutVotes, timeoutCerts, finalized,
                   lastPrepareRound, lastCommitRound, lockedRound, lockedBlock,
                   epoch1Votes, finalizedEpoch1>>

HonestCommit(v, r, b) ==
    /\ v \in Honest
    /\ r \in Rounds
    /\ b \in Blocks
    /\ <<r, b>> \in prepareQCs
    /\ r > lastCommitRound[v]
    /\ r >= lastPrepareRound[v]
    /\ <<v, r>> \notin timeoutVotes
    /\ commitVotes' = commitVotes \cup {<<v, r, b>>}
    /\ lastCommitRound' = [lastCommitRound EXCEPT ![v] = r]
    /\ lastPrepareRound' = [lastPrepareRound EXCEPT ![v] = Max(@, r)]
    /\ lockedRound' = [lockedRound EXCEPT ![v] = IF r >= @ THEN r ELSE @]
    /\ lockedBlock' = [lockedBlock EXCEPT ![v] = IF r >= lockedRound[v] THEN b ELSE @]
    /\ UNCHANGED <<prepareVotes, prepareQCs, timeoutVotes, timeoutCerts, finalized,
                   epoch1Votes, finalizedEpoch1>>

FormCommitQC(r, b) ==
    /\ r \in Rounds
    /\ b \in Blocks
    /\ b \notin finalized
    /\ Cardinality({v \in Honest : <<v, r, b>> \in commitVotes}) + ByzantineCount >= Quorum
    /\ finalized' = finalized \cup {b}
    /\ UNCHANGED <<prepareVotes, prepareQCs, commitVotes, timeoutVotes, timeoutCerts,
                   lastPrepareRound, lastCommitRound, lockedRound, lockedBlock,
                   epoch1Votes, finalizedEpoch1>>

\* Crash-restart: when DurableVoteLock=TRUE, the durable BftSafetyLedger reloads intact;
\* when DurableVoteLock=FALSE (mutant), volatility wipes last-voted and lock state.
CrashRestart(v) ==
    /\ v \in Honest
    /\ IF DurableVoteLock
       THEN UNCHANGED vars
       ELSE /\ (lastPrepareRound[v] > 0 \/ lastCommitRound[v] > 0 \/ lockedRound[v] > 0)
            /\ lastPrepareRound' = [lastPrepareRound EXCEPT ![v] = 0]
            /\ lastCommitRound' = [lastCommitRound EXCEPT ![v] = 0]
            /\ lockedRound' = [lockedRound EXCEPT ![v] = 0]
            /\ lockedBlock' = [lockedBlock EXCEPT ![v] = NONE]
            /\ UNCHANGED <<prepareVotes, prepareQCs, commitVotes, timeoutVotes, timeoutCerts,
                           finalized, epoch1Votes, finalizedEpoch1>>

\* Epoch-boundary handoff lock-retention guard:
\* When RetainContinuingLocks=TRUE, continuing validators in V_0 \cap V_1 NEVER clear their
\* durable boundary-height lock on epoch handoff. When FALSE (mutant), a continuing validator
\* drops its lock after observing a PrepareQC at the boundary height.
EpochHandoffDropLock(v) ==
    /\ EpochReconfigEnabled
    /\ ~RetainContinuingLocks
    /\ v \in ContinuingHonest
    /\ lockedRound[v] > 0
    /\ lockedRound' = [lockedRound EXCEPT ![v] = 0]
    /\ lockedBlock' = [lockedBlock EXCEPT ![v] = NONE]
    /\ UNCHANGED <<prepareVotes, prepareQCs, commitVotes, timeoutVotes, timeoutCerts,
                   finalized, lastPrepareRound, lastCommitRound, epoch1Votes, finalizedEpoch1>>

\* Activation gate for epoch 1 validator set V_1(b):
\* - Safe protocol (EnforceBoundaryQC=TRUE): V_1(b) activates at H+1 ONLY after boundary
\*   block b achieves CommitQC(V_0) (b \in finalized).
\* - Mutant (EnforceBoundaryQC=FALSE / SkipBoundaryQC): V_1(b) activates prematurely upon
\*   seeing a PrepareQC(V_0) for b without CommitQC(V_0).
BoundaryActivated(b) ==
    IF EnforceBoundaryQC
    THEN b \in finalized
    ELSE \E r \in Rounds : <<r, b>> \in prepareQCs

\* Honest validator v in V_1(b) casts at most one vote at height H+1 (single-height uniqueness).
HonestEpoch1Vote(v, b, c) ==
    /\ EpochReconfigEnabled
    /\ b \in Blocks
    /\ c \in Epoch1Blocks
    /\ BoundaryActivated(b)
    /\ v \in HonestEpoch1(b)
    /\ ~\E b0 \in Blocks, c0 \in Epoch1Blocks : <<v, b0, c0>> \in epoch1Votes
    /\ epoch1Votes' = epoch1Votes \cup {<<v, b, c>>}
    /\ UNCHANGED <<epoch0Vars, finalizedEpoch1>>

\* Epoch-1 CommitQC formation under V_1(b): requires QuorumEpoch1 votes from V_1(b).
FormEpoch1CommitQC(b, c) ==
    /\ EpochReconfigEnabled
    /\ b \in Blocks
    /\ c \in Epoch1Blocks
    /\ BoundaryActivated(b)
    /\ <<b, c>> \notin finalizedEpoch1
    /\ Cardinality({v \in HonestEpoch1(b) : <<v, b, c>> \in epoch1Votes}) + ByzantineCountEpoch1 >= QuorumEpoch1
    /\ finalizedEpoch1' = finalizedEpoch1 \cup {<<b, c>>}
    /\ UNCHANGED <<epoch0Vars, epoch1Votes>>

Next ==
    \/ \E v \in Honest, r \in Rounds, b \in Blocks : HonestPrepare(v, r, b)
    \/ \E v \in Honest, r \in Rounds : HonestTimeout(v, r)
    \/ \E r \in Rounds : FormTimeoutCert(r)
    \/ \E r \in Rounds, b \in Blocks : FormPrepareQC(r, b)
    \/ \E v \in Honest, r \in Rounds, b \in Blocks : HonestCommit(v, r, b)
    \/ \E r \in Rounds, b \in Blocks : FormCommitQC(r, b)
    \/ \E v \in Honest : CrashRestart(v)
    \/ \E v \in ContinuingHonest : EpochHandoffDropLock(v)
    \/ \E b \in Blocks : \E c \in Epoch1Blocks, v \in HonestEpoch1(b) : HonestEpoch1Vote(v, b, c)
    \/ \E b \in Blocks, c \in Epoch1Blocks : FormEpoch1CommitQC(b, c)

TypeOK ==
    /\ finalized \subseteq Blocks
    /\ \A v \in Honest : lockedRound[v] \in 0..MaxRound
    /\ finalizedEpoch1 \subseteq (Blocks \X Epoch1Blocks)

\* Safety:
\* 1. No two conflicting boundary blocks are ever finalized at height H (epoch 0).
\* 2. No two conflicting blocks (same or differing boundary parent / validator set)
\*    are ever finalized at height H+1 (epoch 1).
\* 3. Every finalized epoch-1 block extends an epoch-0 CommitQC-finalized boundary block.
Agreement ==
    /\ Cardinality(finalized) <= 1
    /\ Cardinality(finalizedEpoch1) <= 1
    /\ \A pair \in finalizedEpoch1 :
        (~EnforceBoundaryQC \/ pair[1] \in finalized)

=============================================================================
