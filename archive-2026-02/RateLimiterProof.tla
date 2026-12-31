---------------------- MODULE RateLimiterProof ----------------------
(*
 * INDUCTIVE PROOF for RateLimiter
 * 
 * Uses mathematical induction to prove safety without exhaustive exploration.
 * 
 * Proof Structure:
 * 1. Init => IndInv (Base case)
 * 2. IndInv /\ Next => IndInv' (Inductive step)
 * 3. IndInv => Safety (Safety follows from invariant)
 *
 * Author: Dynamis Team
 * Date: January 2026
 *)

EXTENDS Integers, FiniteSets, TLC

CONSTANTS
    CLIENTS,        \* Set of client IPs  
    LIMIT,          \* Max requests per window
    WINDOW_MS       \* Window duration in ms

ASSUME LimitPositive == LIMIT > 0
ASSUME WindowPositive == WINDOW_MS > 0

VARIABLES
    count,          \* count[c] = number of requests in current window
    windowStart,    \* windowStart[c] = timestamp when window started
    clock           \* Global clock (ms)

vars == <<count, windowStart, clock>>

-----------------------------------------------------------------------------
(* Type Invariant *)

TypeOK ==
    /\ count \in [CLIENTS -> Nat]
    /\ windowStart \in [CLIENTS -> Nat]
    /\ clock \in Nat

-----------------------------------------------------------------------------
(* THE INDUCTIVE INVARIANT *)
(* 
 * This is the key insight: we need an invariant that:
 * 1. Is implied by Init
 * 2. Is preserved by every action
 * 3. Implies the safety property
 *)

IndInv ==
    /\ TypeOK
    \* Core: count never exceeds LIMIT
    /\ \A c \in CLIENTS : count[c] <= LIMIT
    \* Temporal: windowStart never exceeds clock
    /\ \A c \in CLIENTS : windowStart[c] <= clock
    \* Consistency: if window not expired, count <= LIMIT is maintained
    /\ \A c \in CLIENTS :
        (clock - windowStart[c] <= WINDOW_MS) => (count[c] <= LIMIT)

-----------------------------------------------------------------------------
(* Initial State *)

Init ==
    /\ count = [c \in CLIENTS |-> 0]
    /\ windowStart = [c \in CLIENTS |-> 0]
    /\ clock = 0

-----------------------------------------------------------------------------
(* Actions *)

(* Request with explicit rate limiting logic *)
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
       /\ UNCHANGED vars  \* Request blocked

(* Time advances *)
Tick ==
    /\ clock' = clock + 1
    /\ UNCHANGED <<count, windowStart>>

(* Big time jump *)
BigTick ==
    /\ clock' = clock + WINDOW_MS
    /\ UNCHANGED <<count, windowStart>>

-----------------------------------------------------------------------------
(* Next State *)

Next ==
    \/ \E c \in CLIENTS : MakeRequest(c)
    \/ Tick
    \/ BigTick

-----------------------------------------------------------------------------
(* PROOF OBLIGATIONS *)

(* Base Case: Init => IndInv *)
InitImpliesIndInv == Init => IndInv

(* Inductive Step: IndInv /\ Next => IndInv' *)
IndInvPreserved == IndInv /\ Next => IndInv'

(* Safety: IndInv => Safety Property *)
Safety == \A c \in CLIENTS : count[c] <= LIMIT
IndInvImpliesSafety == IndInv => Safety

-----------------------------------------------------------------------------
(* 
 * PROOF SKETCH (for TLAPS or manual review):
 *
 * Lemma 1: Init => IndInv
 *   - count = 0 for all clients, clearly <= LIMIT
 *   - windowStart = 0, clock = 0, so windowStart <= clock
 *   - clock - windowStart = 0 <= WINDOW_MS, and count = 0 <= LIMIT
 *   QED
 *
 * Lemma 2: IndInv /\ MakeRequest(c) => IndInv'
 *   Case 2a: windowExpired
 *     - count'[c] = 1 <= LIMIT (since LIMIT > 0)
 *     - windowStart'[c] = clock, so windowStart'[c] <= clock (= clock)
 *     - New window: clock' - windowStart'[c] = 0 <= WINDOW_MS
 *   Case 2b: ~windowExpired /\ count[c] < LIMIT
 *     - count'[c] = count[c] + 1 <= LIMIT
 *     - windowStart unchanged, still <= clock
 *   Case 2c: ~windowExpired /\ count[c] >= LIMIT
 *     - vars unchanged, IndInv trivially preserved
 *   QED
 *
 * Lemma 3: IndInv /\ Tick => IndInv'
 *   - count, windowStart unchanged
 *   - clock' = clock + 1
 *   - windowStart[c] <= clock < clock' = clock + 1
 *   - If window not expired before, may expire now (but count unchanged)
 *   QED
 *
 * Lemma 4: IndInv => Safety
 *   - Direct: IndInv includes count[c] <= LIMIT for all c
 *   QED
 *)

-----------------------------------------------------------------------------
Spec == Init /\ [][Next]_vars

THEOREM SafetyTheorem == Spec => []Safety

=============================================================================
