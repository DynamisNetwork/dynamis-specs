---------------------- MODULE RateLimiterApalache ----------------------
(*
 * TLA+ Specification for Dynamis RateLimitingFilter
 * APALACHE COMPATIBLE - With type annotations
 * 
 * Apalache uses symbolic model checking (SMT) instead of explicit state
 * enumeration, avoiding state explosion for infinite-domain specs.
 *)

EXTENDS Integers, FiniteSets

CONSTANTS
    \* @type: Set(Str);
    CLIENTS,
    \* @type: Int;
    LIMIT,
    \* @type: Int;
    WINDOW_MS

ASSUME LIMIT > 0
ASSUME WINDOW_MS > 0

VARIABLES
    \* @type: Str -> Int;
    count,
    \* @type: Str -> Int;
    windowStart,
    \* @type: Int;
    clock,
    \* @type: Str -> Bool;
    blocked

vars == <<count, windowStart, clock, blocked>>

-----------------------------------------------------------------------------
(* Type Invariant *)

TypeOK ==
    /\ count \in [CLIENTS -> Nat]
    /\ windowStart \in [CLIENTS -> Nat]
    /\ clock \in Nat
    /\ blocked \in [CLIENTS -> BOOLEAN]

-----------------------------------------------------------------------------
(* Initial State *)

Init ==
    /\ count = [c \in CLIENTS |-> 0]
    /\ windowStart = [c \in CLIENTS |-> 0]
    /\ clock = 0
    /\ blocked = [c \in CLIENTS |-> FALSE]

-----------------------------------------------------------------------------
(* Actions *)

(* A client makes a request *)
\* @type: (Str) => Bool;
MakeRequest(c) ==
    LET
        windowExpired == (clock - windowStart[c]) > WINDOW_MS
        newCount == IF windowExpired THEN 1 ELSE count[c] + 1
        newWindowStart == IF windowExpired THEN clock ELSE windowStart[c]
        isBlocked == ~windowExpired /\ count[c] >= LIMIT
    IN
    /\ IF isBlocked THEN
        /\ blocked' = [blocked EXCEPT ![c] = TRUE]
        /\ count' = count
        /\ windowStart' = windowStart
       ELSE
        /\ blocked' = [blocked EXCEPT ![c] = FALSE]
        /\ count' = [count EXCEPT ![c] = newCount]
        /\ windowStart' = [windowStart EXCEPT ![c] = newWindowStart]
    /\ UNCHANGED clock

(* Time advances *)
Tick ==
    /\ clock' = clock + 1
    /\ UNCHANGED <<count, windowStart, blocked>>

(* Time advances by WINDOW_MS *)
WindowTick ==
    /\ clock' = clock + WINDOW_MS
    /\ UNCHANGED <<count, windowStart, blocked>>

-----------------------------------------------------------------------------
(* Next State *)

Next ==
    \/ \E c \in CLIENTS : MakeRequest(c)
    \/ Tick
    \/ WindowTick

-----------------------------------------------------------------------------
(* Safety Properties *)

(* SAFETY: No client can exceed the limit within a window *)
RateLimitRespected ==
    \A c \in CLIENTS : count[c] <= LIMIT

(* SAFETY: Count never goes negative *)
CountNonNegative ==
    \A c \in CLIENTS : count[c] >= 0

(* SAFETY: Window start never exceeds clock *)
WindowStartValid ==
    \A c \in CLIENTS : windowStart[c] <= clock

-----------------------------------------------------------------------------
Spec == Init /\ [][Next]_vars

=============================================================================
