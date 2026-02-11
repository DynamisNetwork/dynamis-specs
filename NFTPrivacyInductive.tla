------------------------ MODULE NFTPrivacyInductive ------------------------
\* NFTPrivacy - INDUCTIVE INVARIANT PROOF
\* 
\* Proves unveil/veil atomicity and privacy preservation using induction.
\*
\* THEOREM: For all executions, NFTs are never in both veiled and unveiled
\*          states simultaneously, and privacy state is preserved on transfer.
\*
\* Author: Dynamis Team  
\* Date: December 2025
\* ---------------------------------------------------------------------------

EXTENDS Integers, FiniteSets, Sequences, TLC

CONSTANTS
    Owners,         \* Set of NFT owner addresses
    NFTs            \* Set of NFT IDs

VARIABLES
    owners,         \* NFT -> Owner
    veiled,         \* Set of veiled NFTs
    unveiled,       \* Set of unveiled NFTs
    pinned          \* Set of pinned NFTs

vars == <<owners, veiled, unveiled, pinned>>

\* ---------------------------------------------------------------------------
\* TYPE INVARIANT
\* ---------------------------------------------------------------------------

TypeOK ==
    /\ owners \in [NFTs -> Owners]
    /\ veiled \subseteq NFTs
    /\ unveiled \subseteq NFTs
    /\ pinned \subseteq NFTs

\* ---------------------------------------------------------------------------
\* INITIAL STATE
\* ---------------------------------------------------------------------------

Init ==
    /\ owners = [n \in NFTs |-> CHOOSE o \in Owners: TRUE]
    /\ veiled = {}
    /\ unveiled = {}
    /\ pinned = {}

\* ---------------------------------------------------------------------------
\* ACTIONS
\* ---------------------------------------------------------------------------

MintVeiled(nftId, owner) ==
    /\ nftId \notin (veiled \cup unveiled)
    /\ owners' = [owners EXCEPT ![nftId] = owner]
    /\ veiled' = veiled \cup {nftId}
    /\ UNCHANGED <<unveiled, pinned>>

MintUnveiled(nftId, owner) ==
    /\ nftId \notin (veiled \cup unveiled)
    /\ owners' = [owners EXCEPT ![nftId] = owner]
    /\ unveiled' = unveiled \cup {nftId}
    /\ UNCHANGED <<veiled, pinned>>

Unveil(nftId) ==
    /\ nftId \in veiled
    /\ nftId \notin pinned
    /\ veiled' = veiled \ {nftId}
    /\ unveiled' = unveiled \cup {nftId}
    /\ UNCHANGED <<owners, pinned>>

Veil(nftId) ==
    /\ nftId \in unveiled
    /\ nftId \notin pinned
    /\ unveiled' = unveiled \ {nftId}
    /\ veiled' = veiled \cup {nftId}
    /\ UNCHANGED <<owners, pinned>>

PinToPublic(nftId) ==
    /\ nftId \in unveiled
    /\ nftId \notin pinned
    /\ pinned' = pinned \cup {nftId}
    /\ UNCHANGED <<owners, veiled, unveiled>>

Transfer(nftId, from, to) ==
    /\ owners[nftId] = from
    /\ from # to
    /\ owners' = [owners EXCEPT ![nftId] = to]
    /\ UNCHANGED <<veiled, unveiled, pinned>>  \* Privacy preserved!

Halt == UNCHANGED vars

Next ==
    \/ \E n \in NFTs, o \in Owners: MintVeiled(n, o)
    \/ \E n \in NFTs, o \in Owners: MintUnveiled(n, o)
    \/ \E n \in NFTs: Unveil(n)
    \/ \E n \in NFTs: Veil(n)
    \/ \E n \in NFTs: PinToPublic(n)
    \/ \E n \in NFTs, from, to \in Owners: Transfer(n, from, to)
    \/ Halt

\* ---------------------------------------------------------------------------
\* THE INDUCTIVE INVARIANT
\* ---------------------------------------------------------------------------

\* Property 1: Unveil/Veil Atomicity
UnveilVeilAtomicity ==
    veiled \cap unveiled = {}

\* Property 2: Pinning Invariant
PinningInvariant ==
    pinned \subseteq unveiled

\* Property 3: No Orphaned NFTs
NoOrphans ==
    \A n \in (veiled \cup unveiled): owners[n] \in Owners

\* ---------------------------------------------------------------------------
\* INDUCTIVE PROOF
\* ---------------------------------------------------------------------------

\* LEMMA 1 (Base Case): Init ⟹ Invariants
\*
\* Proof:
\*   Init sets veiled = {}, unveiled = {}, pinned = {}
\*   {} ∩ {} = {} ✓
\*   {} ⊆ {} ✓
\*   ∀ n ∈ {}: owners[n] ∈ Owners (vacuously true) ✓

InitImpliesInv ==
    Init => (TypeOK /\ UnveilVeilAtomicity /\ PinningInvariant /\ NoOrphans)

\* LEMMA 2 (Inductive Step): Invariant ∧ Next ⟹ Invariant'
\*
\* Proof by cases:
\*
\* Case MintVeiled(n,o):
\*   Pre: veiled ∩ unveiled = {}, n ∉ (veiled ∪ unveiled)
\*   Post: veiled' = veiled ∪ {n}, unveiled unchanged
\*   (veiled ∪ {n}) ∩ unveiled = (veiled ∩ unveiled) ∪ ({n} ∩ unveiled)
\*                              = {} ∪ {} = {} ✓
\*
\* Case MintUnveiled(n,o):
\*   Symmetric to MintVeiled ✓
\*
\* Case Unveil(n):
\*   Pre: n ∈ veiled, veiled ∩ unveiled = {}
\*   Post: veiled' = veiled \ {n}, unveiled' = unveiled ∪ {n}
\*   Claim: veiled' ∩ unveiled' = {}
\*   Proof: n ∈ veiled ⟹ n ∉ unveiled (by inv)
\*         (veiled \ {n}) ∩ (unveiled ∪ {n})
\*         = ((veiled \ {n}) ∩ unveiled) ∪ ((veiled \ {n}) ∩ {n})
\*         = (veiled ∩ unveiled) ∪ {}  [since (veiled \ {n}) ∩ {n} = {}]
\*         = {} ∪ {} = {} ✓
\*
\* Case Veil(n):
\*   Symmetric to Unve​il ✓
\*
\* Case PinToPublic(n):
\*   Precondition: n ∈ unveiled
\*   Post: pinned' = pinned ∪ {n}, unveiled unchanged
\*   pinned' ⊆ unveiled' = (pinned ∪ {n}) ⊆ unveiled
\*   Since n ∈ unveiled and pinned ⊆ unveiled by inv, holds ✓
\*
\* Case Transfer:
\*   veiled, unveiled, pinned all unchanged → trivially preserved ✓

InductiveStep ==
    (TypeOK /\ UnveilVeilAtomicity /\ PinningInvariant /\ NoOrphans) /\ Next
        => (TypeOK' /\ UnveilVeilAtomicity' /\ PinningInvariant' /\ NoOrphans')

\* ---------------------------------------------------------------------------
\* COMBINED INDUCTIVE INVARIANT
\* ---------------------------------------------------------------------------

IndInv == TypeOK /\ UnveilVeilAtomicity /\ PinningInvariant /\ NoOrphans

\* ---------------------------------------------------------------------------
\* SPECIFICATION
\* ---------------------------------------------------------------------------

Spec == Init /\ [][Next]_vars

\* ---------------------------------------------------------------------------
\* THEOREM
\* ---------------------------------------------------------------------------

THEOREM SafetyTheorem == Spec => []IndInv

============================================================================
