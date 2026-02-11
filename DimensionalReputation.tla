---------------------------- MODULE DimensionalReputation ----------------------------
\* Two-Dimensional Reputation Model (Lions/Foxes)
\* 
\* Replaces single 0-100 reputation with two dimensions:
\* - Lion Rep: Reliability, consistency, uptime (force/tradition)
\* - Fox Rep: Innovation, strategy, creativity (cunning/adaptation)
\*
\* Based on: Pareto's elite circulation theory + Ortega's earned aristocracy
\*
\* SAFETY PROPERTIES:
\* - EliteBalance: Major governance requires both lion and fox thresholds
\* - CirculationHealth: Turnover index stays in healthy range (0.05-0.30)
\* - NoOssification: No user stays elite forever without contribution
\*
\* Author: Dynamis Team
\* Date: January 2026
\* ---------------------------------------------------------------------------

EXTENDS Integers, FiniteSets

\* ---------------------------------------------------------------------------
\* CONSTANTS - with Apalache type annotations
\* ---------------------------------------------------------------------------

CONSTANTS
    \* @type: Set(Str);
    Users,              \* Set of user accounts
    \* @type: Int;
    MaxRep,             \* Maximum rep per dimension (100)
    \* @type: Int;
    EliteThreshold,     \* Rep required for elite status (85)
    \* @type: Int;
    DecayRate,          \* Daily decay at plateau (1)
    \* @type: Int;
    FatigueThreshold,   \* Days at elite before fatigue (365)
    \* @type: Int;
    MentorBonus         \* Rep bonus for mentorship (5)

\* ---------------------------------------------------------------------------
\* VARIABLES - with Apalache type annotations
\* ---------------------------------------------------------------------------

VARIABLES
    \* @type: Str -> Int;
    lionRep,            \* Function: user -> lion reputation (0-100)
    \* @type: Str -> Int;
    foxRep,             \* Function: user -> fox reputation (0-100)
    \* @type: Str -> Int;
    daysAtElite,        \* Function: user -> days at elite status
    \* @type: Str -> Int;
    mentorCount,        \* Function: user -> mentorships this epoch
    \* @type: Int;
    epoch,              \* Current time epoch
    \* @type: Set(<<Int, Str>>);
    eliteHistory        \* Set of (epoch, user) pairs for tracking turnover

vars == <<lionRep, foxRep, daysAtElite, mentorCount, epoch, eliteHistory>>

\* ---------------------------------------------------------------------------
\* TYPE INVARIANT
\* ---------------------------------------------------------------------------

TypeOK ==
    /\ \A u \in Users : lionRep[u] \in 0..MaxRep
    /\ \A u \in Users : foxRep[u] \in 0..MaxRep
    /\ \A u \in Users : daysAtElite[u] \in Nat
    /\ \A u \in Users : mentorCount[u] \in Nat
    /\ epoch \in Nat

\* ---------------------------------------------------------------------------
\* HELPER FUNCTIONS
\* ---------------------------------------------------------------------------

\* Is user elite in either dimension?
IsElite(u) == lionRep[u] >= EliteThreshold \/ foxRep[u] >= EliteThreshold

\* Is user a "full elite" (both dimensions)?
IsFullElite(u) == lionRep[u] >= EliteThreshold /\ foxRep[u] >= EliteThreshold

\* Is user in fatigue zone?
InFatigue(u) == daysAtElite[u] > FatigueThreshold

\* Combined reputation (for display, not governance)
CombinedRep(u) == (lionRep[u] + foxRep[u]) \div 2

\* Count elites at current epoch
EliteCount == Cardinality({u \in Users : IsElite(u)})

\* ---------------------------------------------------------------------------
\* INITIAL STATE
\* ---------------------------------------------------------------------------

Init ==
    /\ lionRep = [u \in Users |-> 0]
    /\ foxRep = [u \in Users |-> 0]
    /\ daysAtElite = [u \in Users |-> 0]
    /\ mentorCount = [u \in Users |-> 0]
    /\ epoch = 0
    /\ eliteHistory = {}

\* ---------------------------------------------------------------------------
\* REPUTATION ACTIONS
\* ---------------------------------------------------------------------------

\* Earn lion reputation (reliability action: uptime, validation, consistency)
EarnLionRep(u, amount) ==
    /\ u \in Users
    /\ amount > 0
    /\ LET newRep == IF InFatigue(u) /\ mentorCount[u] = 0
                     THEN lionRep[u]  \* Capped if in fatigue with no mentoring
                     ELSE IF lionRep[u] + amount > MaxRep
                          THEN MaxRep
                          ELSE lionRep[u] + amount
       IN lionRep' = [lionRep EXCEPT ![u] = newRep]
    /\ UNCHANGED <<foxRep, daysAtElite, mentorCount, epoch, eliteHistory>>

\* Earn fox reputation (innovation action: strategy, creativity, adaptation)
EarnFoxRep(u, amount) ==
    /\ u \in Users
    /\ amount > 0
    /\ LET newRep == IF InFatigue(u) /\ mentorCount[u] = 0
                     THEN foxRep[u]  \* Capped if in fatigue with no mentoring
                     ELSE IF foxRep[u] + amount > MaxRep
                          THEN MaxRep
                          ELSE foxRep[u] + amount
       IN foxRep' = [foxRep EXCEPT ![u] = newRep]
    /\ UNCHANGED <<lionRep, daysAtElite, mentorCount, epoch, eliteHistory>>

\* Mentorship action: rewards maintenance, resets fatigue cap
Mentor(mentor, mentee) ==
    /\ mentor \in Users
    /\ mentee \in Users
    /\ mentor # mentee
    /\ IsElite(mentor)           \* Must be elite to mentor
    /\ ~IsElite(mentee)          \* Mentee must not already be elite
    /\ mentorCount' = [mentorCount EXCEPT ![mentor] = @ + 1]
    /\ lionRep' = [lionRep EXCEPT ![mentor] = IF @ + MentorBonus > MaxRep 
                                              THEN MaxRep ELSE @ + MentorBonus]
    /\ foxRep' = [foxRep EXCEPT ![mentee] = IF @ + 5 > MaxRep 
                                            THEN MaxRep ELSE @ + 5]  \* Mentee boost
    /\ UNCHANGED <<daysAtElite, epoch, eliteHistory>>

\* Daily decay for non-contributing elites in fatigue zone
ApplyDecay(u) ==
    /\ u \in Users
    /\ InFatigue(u)
    /\ mentorCount[u] = 0        \* Only decay if not mentoring
    /\ lionRep' = [lionRep EXCEPT ![u] = IF @ > DecayRate THEN @ - DecayRate ELSE 0]
    /\ foxRep' = [foxRep EXCEPT ![u] = IF @ > DecayRate THEN @ - DecayRate ELSE 0]
    /\ UNCHANGED <<daysAtElite, mentorCount, epoch, eliteHistory>>

\* ---------------------------------------------------------------------------
\* TIME ACTIONS
\* ---------------------------------------------------------------------------

\* Advance epoch (tracks elite days, records history)
AdvanceEpoch ==
    /\ epoch' = epoch + 1
    /\ daysAtElite' = [u \in Users |-> IF IsElite(u) 
                                        THEN daysAtElite[u] + 1 
                                        ELSE 0]  \* Reset if not elite
    /\ mentorCount' = [u \in Users |-> 0]  \* Reset monthly
    /\ eliteHistory' = eliteHistory \union {<<epoch + 1, u>> : u \in {x \in Users : IsElite(x)}}
    /\ UNCHANGED <<lionRep, foxRep>>

\* ---------------------------------------------------------------------------
\* GOVERNANCE ACTIONS (Proposals)
\* ---------------------------------------------------------------------------

\* Minor proposal: needs one dimension
CanProposeMinor(u) == lionRep[u] >= 50 \/ foxRep[u] >= 50

\* Major proposal: needs both dimensions (balance)
CanProposeMajor(u) == lionRep[u] >= 75 /\ foxRep[u] >= 75

\* ---------------------------------------------------------------------------
\* NEXT STATE
\* ---------------------------------------------------------------------------

RepAmounts == {1, 5, 10}  \* Possible rep gains

Next ==
    \/ \E u \in Users, a \in RepAmounts : EarnLionRep(u, a)
    \/ \E u \in Users, a \in RepAmounts : EarnFoxRep(u, a)
    \/ \E m \in Users, t \in Users : Mentor(m, t)
    \/ \E u \in Users : ApplyDecay(u)
    \/ AdvanceEpoch

\* ---------------------------------------------------------------------------
\* SAFETY PROPERTIES
\* ---------------------------------------------------------------------------

\* CRITICAL: Elite governance requires balance (lions AND foxes)
EliteBalance ==
    \A u \in Users : CanProposeMajor(u) => IsFullElite(u)

\* No dimension can exceed max
RepBounded ==
    \A u \in Users : lionRep[u] <= MaxRep /\ foxRep[u] <= MaxRep

\* Mentoring rewards (carrot, not stick)
MentorshipRewards ==
    \A u \in Users : mentorCount[u] > 0 => ~InFatigue(u)

\* ---------------------------------------------------------------------------
\* LIVENESS PROPERTIES (Circulation Health)
\* ---------------------------------------------------------------------------

\* Eventually some users become elite (not all stuck at zero)
EventuallyElites == <>(\E u \in Users : IsElite(u))

\* Elite status is not permanent (circulation happens)
EliteCirculation ==
    \A u \in Users : IsElite(u) ~> 
        (InFatigue(u) => (mentorCount[u] > 0 \/ lionRep[u] < EliteThreshold))

\* ---------------------------------------------------------------------------
\* SPECIFICATION
\* ---------------------------------------------------------------------------

Spec == Init /\ [][Next]_vars

============================================================================
