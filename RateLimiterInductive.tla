---------------------- MODULE RateLimiterInductive ----------------------
(*
 * Inductive TLA+ Specification for RateLimiter
 * 
 * Uses a strengthened inductive invariant for efficient verification.
 *)

EXTENDS Integers, FiniteSets, TLC

CONSTANTS
    CLIENTS,        \* Set of client IPs
    LIMIT,          \* Max requests per window
    WINDOW_MS       \* Window duration in ms

ASSUME LIMIT > 0
ASSUME WINDOW_MS > 0
ASSUME LIMIT \in Nat
ASSUME WINDOW_MS \in Nat

VARIABLES
    count,          \* count[c] = number of requests in current window
    windowStart,    \* windowStart[c] = timestamp when window started
    clock           \* Global clock (ms)

vars == <<count, windowStart, clock>>

-----------------------------------------------------------------------------
(* Type Invariant - Simplified for induction *)

MaxClock == 1000  \* Bound for inductive checking

TypeOK ==
    /\ count \in [CLIENTS -> 0..LIMIT]
    /\ windowStart \in [CLIENTS -> 0..MaxClock]
    /\ clock \in 0..MaxClock

-----------------------------------------------------------------------------
(* The Inductive Invariant *)

InductiveInvariant ==
    /\ TypeOK
    \* Core safety: count never exceeds limit
    /\ \A c \in CLIENTS : count[c] <= LIMIT
    \* Window consistency: windowStart is always <= clock
    /\ \A c \in CLIENTS : windowStart[c] <= clock

-----------------------------------------------------------------------------
(* Initial State *)

Init ==
    /\ count = [c \in CLIENTS |-> 0]
    /\ windowStart = [c \in CLIENTS |-> 0]
    /\ clock = 0

-----------------------------------------------------------------------------
(* Actions *)

MakeRequest(c) ==
    LET
        windowExpired == (clock - windowStart[c]) > WINDOW_MS
    IN
    IF windowExpired THEN
        /\ count' = [count EXCEPT ![c] = 1]
        /\ windowStart' = [windowStart EXCEPT ![c] = clock]
        /\ UNCHANGED clock
    ELSE IF count[c] < LIMIT THEN
        /\ count' = [count EXCEPT ![c] = @ + 1]
        /\ UNCHANGED <<windowStart, clock>>
    ELSE
        /\ UNCHANGED vars

Tick ==
    /\ clock < MaxClock
    /\ clock' = clock + 1
    /\ UNCHANGED <<count, windowStart>>

ExpireAllWindows ==
    /\ clock + WINDOW_MS + 1 <= MaxClock
    /\ clock' = clock + WINDOW_MS + 1
    /\ UNCHANGED <<count, windowStart>>

-----------------------------------------------------------------------------
(* Next State *)

Next ==
    \/ \E c \in CLIENTS : MakeRequest(c)
    \/ Tick
    \/ ExpireAllWindows

-----------------------------------------------------------------------------
(* Safety Property *)

Safety == \A c \in CLIENTS : count[c] <= LIMIT

-----------------------------------------------------------------------------
Spec == Init /\ [][Next]_vars

=============================================================================
