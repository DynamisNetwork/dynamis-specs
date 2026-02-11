---------------------------- MODULE Soteria ----------------------------
\* Soteria Dual-Key Protection - TLA+ Formal Specification
\* 
\* This specification models the Soteria dual-signature system where
\* a transaction can ONLY execute if BOTH:
\* 1. Dilithium signature is verified
\* 2. Passkey (WebAuthn) is verified
\*
\* PROPERTY TO PROVE: It is impossible to execute a transaction
\* without both signatures being verified.
\*
\* Author: Dynamis Team
\* Date: December 2025
\* ---------------------------------------------------------------------------

EXTENDS Integers, Sequences, TLC

\* ---------------------------------------------------------------------------
\* CONSTANTS - System configuration
\* ---------------------------------------------------------------------------

CONSTANTS
    Wallets,           \* Set of wallet addresses
    MaxPendingTxs      \* Maximum pending transactions (for model checking bounds)

\* ---------------------------------------------------------------------------
\* VARIABLES - System state
\* ---------------------------------------------------------------------------

VARIABLES
    soteriaEnabled,    \* Set of wallets with Soteria enabled
    pendingTxs,        \* Pending transactions: [wallet: Wallet, amount: Int, id: Int]
    dilithiumSigned,   \* Set of tx IDs that have Dilithium signature
    passkeySigned,     \* Set of tx IDs that have Passkey signature
    executedTxs,       \* Set of tx IDs that have been executed
    nextTxId           \* Counter for generating unique tx IDs

vars == <<soteriaEnabled, pendingTxs, dilithiumSigned, passkeySigned, executedTxs, nextTxId>>

\* ---------------------------------------------------------------------------
\* TYPE INVARIANT - What the state space looks like
\* ---------------------------------------------------------------------------

TypeOK ==
    /\ soteriaEnabled \subseteq Wallets
    /\ dilithiumSigned \subseteq Nat
    /\ passkeySigned \subseteq Nat
    /\ executedTxs \subseteq Nat
    /\ nextTxId \in Nat

\* ---------------------------------------------------------------------------
\* INITIAL STATE
\* ---------------------------------------------------------------------------

Init ==
    /\ soteriaEnabled = {}          \* No wallets enrolled initially
    /\ pendingTxs = <<>>            \* No pending transactions
    /\ dilithiumSigned = {}         \* No signatures
    /\ passkeySigned = {}           \* No signatures
    /\ executedTxs = {}             \* Nothing executed
    /\ nextTxId = 1                 \* Start tx IDs at 1

\* ---------------------------------------------------------------------------
\* ACTIONS
\* ---------------------------------------------------------------------------

\* Enroll a wallet in Soteria dual-key protection
EnrollSoteria(wallet) ==
    /\ wallet \in Wallets
    /\ wallet \notin soteriaEnabled
    /\ soteriaEnabled' = soteriaEnabled \union {wallet}
    /\ UNCHANGED <<pendingTxs, dilithiumSigned, passkeySigned, executedTxs, nextTxId>>

\* Initiate a transaction from a Soteria-enabled wallet
InitiateTransaction(wallet, amount) ==
    /\ wallet \in soteriaEnabled
    /\ amount > 0
    /\ Len(pendingTxs) < MaxPendingTxs
    /\ pendingTxs' = Append(pendingTxs, [wallet |-> wallet, amount |-> amount, id |-> nextTxId])
    /\ nextTxId' = nextTxId + 1
    /\ UNCHANGED <<soteriaEnabled, dilithiumSigned, passkeySigned, executedTxs>>

\* Sign with Dilithium (post-quantum signature)
SignWithDilithium(txId) ==
    /\ \E i \in 1..Len(pendingTxs) : pendingTxs[i].id = txId
    /\ txId \notin dilithiumSigned
    /\ txId \notin executedTxs
    /\ dilithiumSigned' = dilithiumSigned \union {txId}
    /\ UNCHANGED <<soteriaEnabled, pendingTxs, passkeySigned, executedTxs, nextTxId>>

\* Sign with Passkey (WebAuthn biometric)
SignWithPasskey(txId) ==
    /\ \E i \in 1..Len(pendingTxs) : pendingTxs[i].id = txId
    /\ txId \notin passkeySigned
    /\ txId \notin executedTxs
    /\ passkeySigned' = passkeySigned \union {txId}
    /\ UNCHANGED <<soteriaEnabled, pendingTxs, dilithiumSigned, executedTxs, nextTxId>>

\* Execute a transaction - REQUIRES BOTH SIGNATURES
ExecuteTransaction(txId) ==
    /\ \E i \in 1..Len(pendingTxs) : pendingTxs[i].id = txId
    /\ txId \in dilithiumSigned      \* MUST have Dilithium sig
    /\ txId \in passkeySigned        \* MUST have Passkey sig
    /\ txId \notin executedTxs
    /\ executedTxs' = executedTxs \union {txId}
    /\ UNCHANGED <<soteriaEnabled, pendingTxs, dilithiumSigned, passkeySigned, nextTxId>>

\* ---------------------------------------------------------------------------
\* NEXT STATE - All possible transitions
\* ---------------------------------------------------------------------------

\* Use a small set of amounts for model checking (1 is enough to prove safety)
Amounts == {1, 10}

\* Allow system to stutter (do nothing) to avoid false deadlock
Halt == UNCHANGED vars

Next ==
    \/ \E w \in Wallets : EnrollSoteria(w)
    \/ \E w \in Wallets, a \in Amounts : InitiateTransaction(w, a)
    \/ \E id \in 1..nextTxId : SignWithDilithium(id)
    \/ \E id \in 1..nextTxId : SignWithPasskey(id)
    \/ \E id \in 1..nextTxId : ExecuteTransaction(id)
    \/ Halt

\* ---------------------------------------------------------------------------
\* SAFETY PROPERTY - THE CRITICAL INVARIANT
\* ---------------------------------------------------------------------------

\* This is what we want to PROVE:
\* Every executed transaction MUST have both signatures.
\* If TLC finds a counterexample, our model (or implementation) is broken.

DualSignatureRequired ==
    \A txId \in executedTxs :
        /\ txId \in dilithiumSigned
        /\ txId \in passkeySigned

\* No transaction can be executed without dual authorization
\* (Same property, different formulation - uses finite executedTxs set)
NoUnauthorizedExecution ==
    executedTxs \subseteq (dilithiumSigned \intersect passkeySigned)

\* ---------------------------------------------------------------------------
\* LIVENESS PROPERTY (optional - for more advanced modeling)
\* ---------------------------------------------------------------------------

\* Eventually, if a tx has both sigs, it can be executed
\* (This would require fairness constraints)

\* EventualExecution ==
\*     \A txId \in Nat :
\*         (txId \in dilithiumSigned /\ txId \in passkeySigned) ~> txId \in executedTxs

\* ---------------------------------------------------------------------------
\* SPEC - The complete specification
\* ---------------------------------------------------------------------------

Spec == Init /\ [][Next]_vars

\* ---------------------------------------------------------------------------
\* MODEL CHECKING CONFIGURATION
\* ---------------------------------------------------------------------------

\* To check this model, create a Soteria.cfg file with:
\*
\* CONSTANTS
\*     Wallets = {w1, w2}
\*     MaxPendingTxs = 3
\*
\* INIT Init
\* NEXT Next
\*
\* INVARIANTS
\*     TypeOK
\*     DualSignatureRequired
\*     NoUnauthorizedExecution

============================================================================
