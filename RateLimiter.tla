---------------------------- MODULE RateLimiter ----------------------------
(*
 * TLA+ Specification for Dynamis RateLimitingFilter
 * 
 * Models the concurrent rate limiting algorithm with:
 * - Multiple clients (IPs)
 * - Sliding window with atomic counters
 * - Window reset on expiration
 * 
 * Safety: No client exceeds their rate limit
 * Liveness: Counters eventually reset after window expires
 *)

EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS
    CLIENTS,        \* Set of client IPs
    LIMIT,          \* Max requests per window
    WINDOW_MS       \* Window duration in ms

VARIABLES
    count,          \* count[c] = number of requests in current window
    windowStart,    \* windowStart[c] = timestamp when window started
    clock,          \* Global clock (ms)
    blocked,        \* blocked[c] = TRUE if last request was blocked
    totalRequests,  \* totalRequests[c] = total requests made (for verification)
    totalBlocked    \* totalBlocked[c] = total requests blocked

vars == <<count, windowStart, clock, blocked, totalRequests, totalBlocked>>

-----------------------------------------------------------------------------
(* Type Invariant *)

TypeOK ==
    /\ count \in [CLIENTS -> Nat]
    /\ windowStart \in [CLIENTS -> Nat]
    /\ clock \in Nat
    /\ blocked \in [CLIENTS -> BOOLEAN]
    /\ totalRequests \in [CLIENTS -> Nat]
    /\ totalBlocked \in [CLIENTS -> Nat]

-----------------------------------------------------------------------------
(* Initial State *)

Init ==
    /\ count = [c \in CLIENTS |-> 0]
    /\ windowStart = [c \in CLIENTS |-> 0]
    /\ clock = 0
    /\ blocked = [c \in CLIENTS |-> FALSE]
    /\ totalRequests = [c \in CLIENTS |-> 0]
    /\ totalBlocked = [c \in CLIENTS |-> 0]

-----------------------------------------------------------------------------
(* Actions *)

(* A client makes a request *)
MakeRequest(c) ==
    LET
        \* Check if window expired
        windowExpired == (clock - windowStart[c]) > WINDOW_MS
        
        \* New count after potential reset
        newCount == IF windowExpired THEN 1 ELSE count[c] + 1
        
        \* New window start after potential reset
        newWindowStart == IF windowExpired THEN clock ELSE windowStart[c]
        
        \* Is this request blocked?
        isBlocked == ~windowExpired /\ count[c] >= LIMIT
    IN
    /\ IF isBlocked THEN
        \* Request blocked - don't increment count
        /\ blocked' = [blocked EXCEPT ![c] = TRUE]
        /\ count' = count
        /\ windowStart' = windowStart
        /\ totalBlocked' = [totalBlocked EXCEPT ![c] = @ + 1]
       ELSE
        \* Request allowed
        /\ blocked' = [blocked EXCEPT ![c] = FALSE]
        /\ count' = [count EXCEPT ![c] = newCount]
        /\ windowStart' = [windowStart EXCEPT ![c] = newWindowStart]
        /\ totalBlocked' = totalBlocked
    /\ totalRequests' = [totalRequests EXCEPT ![c] = @ + 1]
    /\ UNCHANGED clock

(* Time advances *)
Tick ==
    /\ clock' = clock + 1
    /\ UNCHANGED <<count, windowStart, blocked, totalRequests, totalBlocked>>

(* Time advances by WINDOW_MS (for faster exploration) *)
WindowTick ==
    /\ clock' = clock + WINDOW_MS
    /\ UNCHANGED <<count, windowStart, blocked, totalRequests, totalBlocked>>

-----------------------------------------------------------------------------
(* Next State *)

Next ==
    \/ \E c \in CLIENTS : MakeRequest(c)
    \/ Tick
    \/ WindowTick

-----------------------------------------------------------------------------
(* Fairness *)

Fairness ==
    /\ WF_vars(Tick)
    /\ WF_vars(WindowTick)
    /\ \A c \in CLIENTS : WF_vars(MakeRequest(c))

Spec == Init /\ [][Next]_vars /\ Fairness

-----------------------------------------------------------------------------
(* Safety Properties *)

(* SAFETY: No client can exceed the limit within a window *)
RateLimitRespected ==
    \A c \in CLIENTS : count[c] <= LIMIT

(* SAFETY: If a client is at limit, next request is blocked *)
BlockedWhenAtLimit ==
    \A c \in CLIENTS :
        (count[c] >= LIMIT /\ (clock - windowStart[c]) <= WINDOW_MS)
        => blocked[c]

(* SAFETY: Count never goes negative *)
CountNonNegative ==
    \A c \in CLIENTS : count[c] >= 0

-----------------------------------------------------------------------------
(* Liveness Properties *)

(* LIVENESS: A blocked client will eventually be unblocked *)
EventuallyUnblocked ==
    \A c \in CLIENTS : blocked[c] ~> ~blocked[c]

(* LIVENESS: Counters eventually reset *)
EventuallyReset ==
    \A c \in CLIENTS : (count[c] > 0) ~> (count[c] = 0 \/ count[c] = 1)

-----------------------------------------------------------------------------
(* Inductive Invariant Candidates *)

(* Strengthened invariant for inductive proof *)
InductiveInv ==
    /\ TypeOK
    /\ RateLimitRespected
    /\ \A c \in CLIENTS : 
        (clock - windowStart[c]) <= WINDOW_MS => count[c] <= LIMIT
    /\ \A c \in CLIENTS :
        windowStart[c] <= clock

=============================================================================
\* Configuration for TLC:
\* CONSTANTS:
\*   CLIENTS = {"client1", "client2"}
\*   LIMIT = 3
\*   WINDOW_MS = 5
