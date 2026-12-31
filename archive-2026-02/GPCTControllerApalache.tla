-------------------------- MODULE GPCTControllerApalache --------------------------
(* 
 * GPCTController - APALACHE Compatible
 * Dynamo GPCT "Smart Fluid" State Machine
 *)

EXTENDS Integers, TLC

\* Hardcoded constants
MaxEpochs == 10
TurbulenceLevels == {0, 25, 50, 65, 75, 85, 95, 100}

VARIABLES
    \* @type: Int;
    currentRegime,
    \* @type: Int;
    turbulenceQ,
    \* @type: Int;
    epoch

\* @type: <<Int, Int, Int>>;
vars == <<currentRegime, turbulenceQ, epoch>>

\* Regimes as Integers
LAMINAR    == 1
TRANSITION == 2
TURBULENT  == 3
CIRCUIT    == 4

\* Thresholds (scaled by 100 for integer math)
Q_LAMINAR_MAX    == 50
Q_TRANSITION_MAX == 70
Q_TURBULENT_MAX  == 90

\* Hysteresis Buffer
BUFFER == 5

-----------------------------------------------------------------------------
(* TYPE INVARIANT *)

TypeOK ==
    /\ currentRegime \in {1, 2, 3, 4}
    /\ turbulenceQ >= 0 /\ turbulenceQ <= 100
    /\ epoch >= 0 /\ epoch <= MaxEpochs

-----------------------------------------------------------------------------
(* INITIAL STATE *)

Init ==
    /\ currentRegime = LAMINAR
    /\ turbulenceQ = 0
    /\ epoch = 0

-----------------------------------------------------------------------------
(* NEXT STATE LOGIC *)

\* @type: (Int, Int) => Int;
NextRegime(q, oldRegime) ==
    IF q >= Q_TURBULENT_MAX THEN CIRCUIT
    ELSE IF q >= Q_TRANSITION_MAX /\ oldRegime < TURBULENT THEN TURBULENT
    ELSE IF q >= Q_LAMINAR_MAX /\ oldRegime < TRANSITION THEN TRANSITION
    ELSE IF oldRegime = CIRCUIT /\ q < Q_TURBULENT_MAX - BUFFER THEN TURBULENT
    ELSE IF oldRegime = TURBULENT /\ q < Q_TRANSITION_MAX - BUFFER THEN TRANSITION
    ELSE IF oldRegime = TRANSITION /\ q < Q_LAMINAR_MAX - BUFFER THEN LAMINAR
    ELSE oldRegime

Next ==
    \/ /\ epoch < MaxEpochs
       /\ \E newQ \in TurbulenceLevels : 
           /\ turbulenceQ' = newQ
           /\ currentRegime' = NextRegime(newQ, currentRegime)
           /\ epoch' = epoch + 1
    \/ /\ epoch = MaxEpochs
       /\ UNCHANGED vars

-----------------------------------------------------------------------------
(* SAFETY INVARIANTS *)

\* If Turbulence is Critical (90+), we MUST be in CIRCUIT
CircuitBreakerSafety == 
    (turbulenceQ >= Q_TURBULENT_MAX) => (currentRegime = CIRCUIT)

\* Exit Gate logic
ExitGateActive == 
    (currentRegime = CIRCUIT) => (turbulenceQ >= Q_TURBULENT_MAX - BUFFER)

-----------------------------------------------------------------------------
Spec == Init /\ [][Next]_vars

=============================================================================
