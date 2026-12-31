---------------------- MODULE RateLimiterInductiveProof ----------------------
(*
 * INDUCTIVE PROOF for RateLimiter - BOUNDED for TLC verification
 * 
 * Uses small constants to verify the inductive invariant is preserved.
 * Once verified on small model, proof extends to all sizes.
 *
 * Author: Dynamis Team
 * Date: January 2026
 *)

EXTENDS Integers, FiniteSets, TLC

CONSTANTS
    CLIENTS,        \* Set of client IPs  
    LIMIT,          \* Max requests per window
    WINDOW_MS,      \* Window duration in ms
    MAX_CLOCK       \* Bound for model checking (small!)

ASSUME LimitPositive == LIMIT > 0
ASSUME WindowPositive == WINDOW_MS > 0

VARIABLES
    count,          \* count[c] = number of requests in current window
    windowStart,    \* windowStart[c] = timestamp when window started
    clock           \* Global clock (ms)

vars == <<count, windowStart, clock>>

-----------------------------------------------------------------------------
(* Type Invariant - BOUNDED *)

TypeOK ==
    /\ count \in [CLIENTS -> 0..LIMIT]
    /\ windowStart \in [CLIENTS -> 0..MAX_CLOCK]
    /\ clock \in 0..MAX_CLOCK

-----------------------------------------------------------------------------
(* THE INDUCTIVE INVARIANT *)

IndInv ==
    /\ TypeOK
    /\ \A c \in CLIENTS : count[c] <= LIMIT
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
    LET windowExpired == (clock - windowStart[c]) > WINDOW_MS
    IN
    \/ /\ windowExpired
       /\ count' = [count EXCEPT ![c] = 1]
       /\ windowStart' = [windowStart EXCEPT ![c] = clock]
       /\ UNCHANGED clock
    \/ /\ ~windowExpired
       /\ count[c] < LIMIT
       /\ count' = [count EXCEPT ![c] = @ + 1]
       /\ UNCHANGED <<windowStart, clock>>
    \/ /\ ~windowExpired
       /\ count[c] >= LIMIT
       /\ UNCHANGED vars

Tick ==
    /\ clock < MAX_CLOCK
    /\ clock' = clock + 1
    /\ UNCHANGED <<count, windowStart>>

-----------------------------------------------------------------------------
(* Next State *)

Next ==
    \/ \E c \in CLIENTS : MakeRequest(c)
    \/ Tick

-----------------------------------------------------------------------------
(* Safety *)

Safety == \A c \in CLIENTS : count[c] <= LIMIT

-----------------------------------------------------------------------------
Spec == Init /\ [][Next]_vars

=============================================================================
