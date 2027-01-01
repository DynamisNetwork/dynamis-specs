; Unbounded Symbolic Aggregate-Accounting Inductive Proof for Option 2B:
; Height-Gated Peregrine L1 DRC-20 Bridge (V3), Hummingbird L2 Multi-Asset
; Supply-Cycling Ledger (V28), asset_conservation_overflow Slashing,
; Watchtower-Free Cross-Rollup Custody Isolation, and C1 Disjoint Escape Hatch.
;
; Explicit Proof Scope and Claim Boundary (Zero Semantic Inflation):
;   - What this Z3 script proves: unbounded integer aggregate-accounting
;     conservation, strict cutoff no-stranding, watchtower-free cross-rollup
;     custody isolation, and per-item state-machine invariants over arbitrary
;     MaxSupply >= 1, l1Height >= 0, positive amounts amt > 0, and N >= 2
;     rollups, assuming each per-rollup finite-sum accumulator faithfully
;     tracks its non-negative member elements (the finite-sum part-whole
;     precondition: member <= aggregate_sum).
;   - What this Z3 script does NOT prove: element-to-sum coupling without
;     ghost accumulators (concrete finite-set SumOver(S, f) faithfulness
;     without aggregate accumulators is verified by TLC in
;     HummingbirdDrc20BridgeEscape.tla across reachable BFS, C1 coexistence,
;     watchtower-free Byzantine isolation, and exhaustive bounded consecution).
;
; Verification obligations checked by Z3 (52 total):
;   Part 1 (19 sat):   Non-vacuity witnesses for Init, IndInv, T1..T16 (with
;                      non-trivial covH >= 1 / sWd >= 1 on T7 and active pending
;                      settlement on T14) plus supply cycling l2Minted_p > MaxSupply.
;   Part 2 (19 unsat): Unconstrained unbounded proofs: Initiation, Safety
;                      Implication, Inductive Consecution T1..T16, and
;                      Watchtower-Free Byzantine Cross-Rollup Isolation on T12
;                      (making rollupLocked[r_a] >= payAmt live).
;   Part 3 (9 sat):    4 individual strengthening ablations (proving all 4
;                      strengthening predicates are individually necessary) +
;                      5 full-frame mutated transition falsifications (M1..M5)
;                      with ZERO unconstrained post-state indices.
;   Part 4 (5 unsat):  5 anti-sabotage unmutated control checks proving each
;                      M1..M5 query turns unsat when its single mutation is removed.

(set-logic ALL)
(set-option :smt.random_seed 42)

; ---------------------------------------------------------------------------
; Constants and Enum Encodings
; ---------------------------------------------------------------------------

(declare-const MaxSupply Int)
(assert (>= MaxSupply 1))

(define-fun NoSettlement () Int (- 1))

(define-fun ST_ACTIVE () Int 0)
(define-fun ST_ESCAPE () Int 1)

(define-fun SS_NONE () Int 0)
(define-fun SS_PENDING () Int 1)
(define-fun SS_FINALIZED () Int 2)
(define-fun SS_SLASHED () Int 3)

(define-fun WS_NONE () Int 0)
(define-fun WS_ESCROWED () Int 1)
(define-fun WS_CLAIMED () Int 2)
(define-fun WS_REFUNDED () Int 3)

; Arbitrary distinct symbolic rollups r_a (acting) and r_b (sibling);
; restLocked tracks the non-negative sum of all remaining rollups r != r_a, r_b.
(declare-const r_a Int)
(declare-const r_b Int)
(assert (not (= r_a r_b)))

; ---------------------------------------------------------------------------
; Pre-State Variables
; ---------------------------------------------------------------------------

(declare-const l1H Int)
(declare-const vaultBal Int)
(declare-const restLocked Int)

(declare-const rollupLocked (Array Int Int))
(declare-const rollupStatus (Array Int Int))
(declare-const lastFinCoveredH (Array Int Int))
(declare-const maxCreditedH (Array Int Int))
(declare-const pendingSettle (Array Int Int))
(declare-const pendCoveredH (Array Int Int))
(declare-const pendOverflowFraud (Array Int Bool))

(declare-const sumL2Avail (Array Int Int))
(declare-const l2Reserved (Array Int Int))
(declare-const l2Withdrawn (Array Int Int))
(declare-const l2Minted (Array Int Int))
(declare-const sumTotalDeposits (Array Int Int))
(declare-const sumUncreditedDeposits (Array Int Int))
(declare-const sumUnclaimedFinWd (Array Int Int))
(declare-const sumUnclaimedAllWd (Array Int Int))
(declare-const sumPendWd (Array Int Int))
(declare-const sumUnescapedFinState (Array Int Int))
(declare-const sumPendState (Array Int Int))
(declare-const sumPostCutoffUnescapedDep (Array Int Int))
(declare-const sumPostPendCutoffUnescapedDep (Array Int Int))

(declare-const escapedState (Array Int (Array Int Bool)))
(declare-const finStateSnap (Array Int (Array Int Int)))
(declare-const pendStateSnap (Array Int (Array Int Int)))
(declare-const l2Avail (Array Int (Array Int Int)))

(declare-const depExists (Array Int Bool))
(declare-const depRollup (Array Int Int))
(declare-const depUser (Array Int Int))
(declare-const depAmount (Array Int Int))
(declare-const depHeight (Array Int Int))
(declare-const depCredited (Array Int Bool))
(declare-const depEscaped (Array Int Bool))

(declare-const settleStatus (Array Int Int))
(declare-const settleRollup (Array Int Int))

(declare-const wdStatus (Array Int Int))
(declare-const wdRollup (Array Int Int))
(declare-const wdUser (Array Int Int))
(declare-const wdSettle (Array Int Int))
(declare-const wdAmount (Array Int Int))
(declare-const wdL1Claimed (Array Int Bool))
(declare-const wdInflatedClaim (Array Int Bool))

; ---------------------------------------------------------------------------
; Post-State Variables (Primed with _p)
; ---------------------------------------------------------------------------

(declare-const l1H_p Int)
(declare-const vaultBal_p Int)
(declare-const restLocked_p Int)

(declare-const rollupLocked_p (Array Int Int))
(declare-const rollupStatus_p (Array Int Int))
(declare-const lastFinCoveredH_p (Array Int Int))
(declare-const maxCreditedH_p (Array Int Int))
(declare-const pendingSettle_p (Array Int Int))
(declare-const pendCoveredH_p (Array Int Int))
(declare-const pendOverflowFraud_p (Array Int Bool))

(declare-const sumL2Avail_p (Array Int Int))
(declare-const l2Reserved_p (Array Int Int))
(declare-const l2Withdrawn_p (Array Int Int))
(declare-const l2Minted_p (Array Int Int))
(declare-const sumTotalDeposits_p (Array Int Int))
(declare-const sumUncreditedDeposits_p (Array Int Int))
(declare-const sumUnclaimedFinWd_p (Array Int Int))
(declare-const sumUnclaimedAllWd_p (Array Int Int))
(declare-const sumPendWd_p (Array Int Int))
(declare-const sumUnescapedFinState_p (Array Int Int))
(declare-const sumPendState_p (Array Int Int))
(declare-const sumPostCutoffUnescapedDep_p (Array Int Int))
(declare-const sumPostPendCutoffUnescapedDep_p (Array Int Int))

(declare-const escapedState_p (Array Int (Array Int Bool)))
(declare-const finStateSnap_p (Array Int (Array Int Int)))
(declare-const pendStateSnap_p (Array Int (Array Int Int)))
(declare-const l2Avail_p (Array Int (Array Int Int)))

(declare-const depExists_p (Array Int Bool))
(declare-const depRollup_p (Array Int Int))
(declare-const depUser_p (Array Int Int))
(declare-const depAmount_p (Array Int Int))
(declare-const depHeight_p (Array Int Int))
(declare-const depCredited_p (Array Int Bool))
(declare-const depEscaped_p (Array Int Bool))

(declare-const settleStatus_p (Array Int Int))
(declare-const settleRollup_p (Array Int Int))

(declare-const wdStatus_p (Array Int Int))
(declare-const wdRollup_p (Array Int Int))
(declare-const wdUser_p (Array Int Int))
(declare-const wdSettle_p (Array Int Int))
(declare-const wdAmount_p (Array Int Int))
(declare-const wdL1Claimed_p (Array Int Bool))
(declare-const wdInflatedClaim_p (Array Int Bool))

; ---------------------------------------------------------------------------
; Parameterized Safety & Inductive Invariant Predicates (Shared by Pre & Post)
; ---------------------------------------------------------------------------

(define-fun VaultSolvencyAt (
    (vb Int) (rl (Array Int Int)) (rest Int)
) Bool
  (and
    (>= vb 0)
    (>= rest 0)
    (= vb (+ (select rl r_a) (select rl r_b) rest))
  )
)

(define-fun CrossRollupIsolationAt (
    (rl (Array Int Int)) (std (Array Int Int))
) Bool
  (forall ((r Int))
    (and
      (>= (select rl r) 0)
      (<= (select rl r) (select std r))
    )
  )
)

(define-fun L2SupplyCyclingAt (
    (sla (Array Int Int)) (l2r (Array Int Int)) (l2w (Array Int Int)) (l2m (Array Int Int))
) Bool
  (forall ((r Int))
    (and
      (>= (select sla r) 0)
      (>= (select l2r r) 0)
      (>= (select l2w r) 0)
      (>= (select l2m r) 0)
      (= (+ (select sla r) (select l2r r) (select l2w r)) (select l2m r))
      (<= (+ (select sla r) (select l2r r)) MaxSupply)
    )
  )
)

(define-fun FinalizedEscapeSolvencyAt (
    (rl (Array Int Int))
    (sufs (Array Int Int))
    (sufw (Array Int Int))
    (spcd (Array Int Int))
) Bool
  (forall ((r Int))
    (and
      (>= (select sufs r) 0)
      (>= (select sufw r) 0)
      (>= (select spcd r) 0)
      (<= (+ (select sufs r) (select sufw r) (select spcd r)) (select rl r))
    )
  )
)

(define-fun NoStrandedPostAnchorDepositAt (
    (lfch (Array Int Int))
    (de (Array Int Bool)) (dr (Array Int Int)) (dh (Array Int Int)) (dc (Array Int Bool))
) Bool
  (forall ((d Int))
    (=> (and (select de d) (<= (select dh d) (select lfch (select dr d))))
        (select dc d)))
)

(define-fun SafetyAt (
    (vb Int) (rl (Array Int Int)) (rest Int) (std (Array Int Int))
    (sla (Array Int Int)) (l2r (Array Int Int)) (l2w (Array Int Int)) (l2m (Array Int Int))
    (sufs (Array Int Int)) (sufw (Array Int Int)) (spcd (Array Int Int))
    (lfch (Array Int Int))
    (de (Array Int Bool)) (dr (Array Int Int)) (dh (Array Int Int)) (dc (Array Int Bool))
) Bool
  (and
    (VaultSolvencyAt vb rl rest)
    (CrossRollupIsolationAt rl std)
    (L2SupplyCyclingAt sla l2r l2w l2m)
    (FinalizedEscapeSolvencyAt rl sufs sufw spcd)
    (NoStrandedPostAnchorDepositAt lfch de dr dh dc)
  )
)

(define-fun ActiveCustodyAt (
    (rs (Array Int Int)) (rl (Array Int Int))
    (sla (Array Int Int)) (suaw (Array Int Int)) (sucd (Array Int Int))
) Bool
  (forall ((r Int))
    (=> (= (select rs r) ST_ACTIVE)
        (= (select rl r) (+ (select sla r) (select suaw r) (select sucd r))))
  )
)

(define-fun PendingEscapeSolvencyAt (
    (rl (Array Int Int)) (ps (Array Int Int)) (pof (Array Int Bool))
    (sps (Array Int Int)) (sufw (Array Int Int)) (spw (Array Int Int)) (sppd (Array Int Int))
) Bool
  (forall ((r Int))
    (=> (and (not (= (select ps r) NoSettlement)) (not (select pof r)))
        (<= (+ (select sps r) (select sufw r) (select spw r) (select sppd r))
            (select rl r)))
  )
)

(define-fun AggregateAndCutoffAt (
    (h Int)
    (rs (Array Int Int))
    (lfch (Array Int Int)) (mch (Array Int Int))
    (ps (Array Int Int)) (pch (Array Int Int)) (pof (Array Int Bool))
    (std (Array Int Int)) (sucd (Array Int Int))
    (sufw (Array Int Int)) (suaw (Array Int Int)) (spw (Array Int Int))
    (sufs (Array Int Int)) (sps (Array Int Int))
    (spcd (Array Int Int)) (sppd (Array Int Int))
    (esc (Array Int (Array Int Bool)))
    (fs (Array Int (Array Int Int)))
    (psnap (Array Int (Array Int Int)))
    (la (Array Int (Array Int Int)))
    (de (Array Int Bool)) (dr (Array Int Int)) (dh (Array Int Int)) (dc (Array Int Bool))
) Bool
  (and
    (>= h 0)
    (forall ((r Int))
      (and
        (or (= (select rs r) ST_ACTIVE) (= (select rs r) ST_ESCAPE))
        (>= (select lfch r) 0)
        (or (= (select lfch r) 0) (< (select lfch r) h))
        (>= (select mch r) 0)
        (<= (select mch r) h)
        (>= (select std r) 0)
        (>= (select sucd r) 0)
        (<= (select sucd r) (select std r))
        (>= (select suaw r) 0)
        (>= (select spw r) 0)
        (>= (select suaw r) (+ (select sufw r) (select spw r)))
        (<= (select sufs r) MaxSupply)
        (>= (select sps r) 0)
        (<= (select sps r) MaxSupply)
        (>= (select sppd r) 0)
        (=> (= (select ps r) NoSettlement)
            (and
              (not (select pof r))
              (= (select pch r) 0)
              (= (select sps r) 0)
              (= (select spw r) 0)
              (= (select sppd r) 0)))
        (=> (not (= (select ps r) NoSettlement))
            (and
              (= (select rs r) ST_ACTIVE)
              (>= (select ps r) 0)
              (>= (select pch r) (select lfch r))
              (or (= (select pch r) 0) (< (select pch r) h))))
        (=> (select pof r)
            (and
              (not (= (select ps r) NoSettlement))
              (= (select pch r) (select lfch r))
              (= (select sps r) 0)))
        (=> (= (select rs r) ST_ESCAPE)
            (and (= (select ps r) NoSettlement) (not (select pof r))))
      )
    )
    (forall ((d Int))
      (=> (and (select de d)
               (not (= (select ps (select dr d)) NoSettlement))
               (<= (select dh d) (select pch (select dr d))))
          (select dc d)))
    (forall ((r Int) (u Int))
      (and
        (>= (select (select la r) u) 0)
        (>= (select (select fs r) u) 0)
        (>= (select (select psnap r) u) 0)
        (=> (= (select rs r) ST_ACTIVE) (not (select (select esc r) u)))
        (=> (or (= (select ps r) NoSettlement) (select pof r))
            (= (select (select psnap r) u) 0))
      )
    )
  )
)

(define-fun ItemsConsistencyAt (
    (h Int)
    (rs (Array Int Int))
    (lfch (Array Int Int)) (mch (Array Int Int))
    (ps (Array Int Int)) (pof (Array Int Bool))
    (de (Array Int Bool)) (dr (Array Int Int)) (da (Array Int Int))
    (dh (Array Int Int)) (dc (Array Int Bool)) (desc (Array Int Bool))
    (ss (Array Int Int)) (sr (Array Int Int))
    (ws (Array Int Int)) (wr (Array Int Int)) (wset (Array Int Int))
    (wa (Array Int Int)) (wcl (Array Int Bool)) (winf (Array Int Bool))
) Bool
  (and
    (forall ((d Int))
      (and
        (=> (not (select de d))
            (and (= (select da d) 0) (= (select dh d) 0)
                 (not (select dc d)) (not (select desc d))))
        (=> (select de d)
            (and (> (select da d) 0)
                 (>= (select dh d) 1)
                 (<= (select dh d) h)
                 (=> (select dc d) (<= (select dh d) (select mch (select dr d))))
                 (=> (= (select rs (select dr d)) ST_ACTIVE) (not (select desc d)))
                 (=> (select desc d)
                     (and (= (select rs (select dr d)) ST_ESCAPE)
                          (> (select dh d) (select lfch (select dr d)))))))
      )
    )
    (forall ((s Int))
      (and
        (or (= (select ss s) SS_NONE) (= (select ss s) SS_PENDING)
            (= (select ss s) SS_FINALIZED) (= (select ss s) SS_SLASHED))
        (= (= (select ss s) SS_PENDING)
           (and (>= s 0) (= (select ps (select sr s)) s)))
      )
    )
    (forall ((r Int))
      (=> (not (= (select ps r) NoSettlement))
          (and (= (select ss (select ps r)) SS_PENDING)
               (= (select sr (select ps r)) r)))
    )
    (forall ((w1 Int) (w2 Int))
      (=> (and (not (= (select ws w1) WS_NONE))
               (not (= (select ws w2) WS_NONE))
               (= (select wset w1) (select wset w2)))
          (= (select wr w1) (select wr w2))))
    (forall ((w Int))
      (and
        (or (= (select ws w) WS_NONE) (= (select ws w) WS_ESCROWED)
            (= (select ws w) WS_CLAIMED) (= (select ws w) WS_REFUNDED))
        (=> (= (select ws w) WS_NONE)
            (and (= (select wa w) 0) (not (select wcl w)) (not (select winf w))))
        (=> (not (= (select ws w) WS_NONE))
            (and (> (select wa w) 0)
                 (>= (select wset w) 0)
                 (=> (not (= (select ss (select wset w)) SS_NONE))
                     (= (select sr (select wset w)) (select wr w)))
                 (=> (= (select ws w) WS_CLAIMED) (select wcl w))
                 (=> (= (select ws w) WS_REFUNDED)
                     (and (not (select wcl w)) (not (select winf w))
                          (= (select ss (select wset w)) SS_SLASHED)))
                 (=> (select wcl w) (= (select ss (select wset w)) SS_FINALIZED))
                 (=> (select winf w)
                     (and (= (select ss (select wset w)) SS_PENDING)
                          (= (select ps (select wr w)) (select wset w))
                          (select pof (select wr w))))))
      )
    )
  )
)

(define-fun IndInv () Bool
  (and
    (SafetyAt vaultBal rollupLocked restLocked sumTotalDeposits
              sumL2Avail l2Reserved l2Withdrawn l2Minted
              sumUnescapedFinState sumUnclaimedFinWd sumPostCutoffUnescapedDep
              lastFinCoveredH depExists depRollup depHeight depCredited)
    (ActiveCustodyAt rollupStatus rollupLocked sumL2Avail sumUnclaimedAllWd sumUncreditedDeposits)
    (PendingEscapeSolvencyAt rollupLocked pendingSettle pendOverflowFraud
                             sumPendState sumUnclaimedFinWd sumPendWd sumPostPendCutoffUnescapedDep)
    (AggregateAndCutoffAt l1H rollupStatus lastFinCoveredH maxCreditedH
                          pendingSettle pendCoveredH pendOverflowFraud
                          sumTotalDeposits sumUncreditedDeposits
                          sumUnclaimedFinWd sumUnclaimedAllWd sumPendWd
                          sumUnescapedFinState sumPendState
                          sumPostCutoffUnescapedDep sumPostPendCutoffUnescapedDep
                          escapedState finStateSnap pendStateSnap l2Avail
                          depExists depRollup depHeight depCredited)
    (ItemsConsistencyAt l1H rollupStatus lastFinCoveredH maxCreditedH
                        pendingSettle pendOverflowFraud
                        depExists depRollup depAmount depHeight depCredited depEscaped
                        settleStatus settleRollup
                        wdStatus wdRollup wdSettle wdAmount wdL1Claimed wdInflatedClaim)
  )
)

(define-fun IndInvPrime () Bool
  (and
    (SafetyAt vaultBal_p rollupLocked_p restLocked_p sumTotalDeposits_p
              sumL2Avail_p l2Reserved_p l2Withdrawn_p l2Minted_p
              sumUnescapedFinState_p sumUnclaimedFinWd_p sumPostCutoffUnescapedDep_p
              lastFinCoveredH_p depExists_p depRollup_p depHeight_p depCredited_p)
    (ActiveCustodyAt rollupStatus_p rollupLocked_p sumL2Avail_p sumUnclaimedAllWd_p sumUncreditedDeposits_p)
    (PendingEscapeSolvencyAt rollupLocked_p pendingSettle_p pendOverflowFraud_p
                             sumPendState_p sumUnclaimedFinWd_p sumPendWd_p sumPostPendCutoffUnescapedDep_p)
    (AggregateAndCutoffAt l1H_p rollupStatus_p lastFinCoveredH_p maxCreditedH_p
                          pendingSettle_p pendCoveredH_p pendOverflowFraud_p
                          sumTotalDeposits_p sumUncreditedDeposits_p
                          sumUnclaimedFinWd_p sumUnclaimedAllWd_p sumPendWd_p
                          sumUnescapedFinState_p sumPendState_p
                          sumPostCutoffUnescapedDep_p sumPostPendCutoffUnescapedDep_p
                          escapedState_p finStateSnap_p pendStateSnap_p l2Avail_p
                          depExists_p depRollup_p depHeight_p depCredited_p)
    (ItemsConsistencyAt l1H_p rollupStatus_p lastFinCoveredH_p maxCreditedH_p
                        pendingSettle_p pendOverflowFraud_p
                        depExists_p depRollup_p depAmount_p depHeight_p depCredited_p depEscaped_p
                        settleStatus_p settleRollup_p
                        wdStatus_p wdRollup_p wdSettle_p wdAmount_p wdL1Claimed_p wdInflatedClaim_p)
  )
)

(define-fun SafetyOnly () Bool
  (SafetyAt vaultBal rollupLocked restLocked sumTotalDeposits
            sumL2Avail l2Reserved l2Withdrawn l2Minted
            sumUnescapedFinState sumUnclaimedFinWd sumPostCutoffUnescapedDep
            lastFinCoveredH depExists depRollup depHeight depCredited)
)

(define-fun SafetyOnlyPrime () Bool
  (SafetyAt vaultBal_p rollupLocked_p restLocked_p sumTotalDeposits_p
            sumL2Avail_p l2Reserved_p l2Withdrawn_p l2Minted_p
            sumUnescapedFinState_p sumUnclaimedFinWd_p sumPostCutoffUnescapedDep_p
            lastFinCoveredH_p depExists_p depRollup_p depHeight_p depCredited_p)
)

; ---------------------------------------------------------------------------
; Initial State
; ---------------------------------------------------------------------------

(define-fun InitState () Bool
  (and
    (= l1H 0)
    (= vaultBal 0)
    (= restLocked 0)
    (= rollupLocked ((as const (Array Int Int)) 0))
    (= rollupStatus ((as const (Array Int Int)) ST_ACTIVE))
    (= lastFinCoveredH ((as const (Array Int Int)) 0))
    (= maxCreditedH ((as const (Array Int Int)) 0))
    (= pendingSettle ((as const (Array Int Int)) NoSettlement))
    (= pendCoveredH ((as const (Array Int Int)) 0))
    (= pendOverflowFraud ((as const (Array Int Bool)) false))
    (= sumL2Avail ((as const (Array Int Int)) 0))
    (= l2Reserved ((as const (Array Int Int)) 0))
    (= l2Withdrawn ((as const (Array Int Int)) 0))
    (= l2Minted ((as const (Array Int Int)) 0))
    (= sumTotalDeposits ((as const (Array Int Int)) 0))
    (= sumUncreditedDeposits ((as const (Array Int Int)) 0))
    (= sumUnclaimedFinWd ((as const (Array Int Int)) 0))
    (= sumUnclaimedAllWd ((as const (Array Int Int)) 0))
    (= sumPendWd ((as const (Array Int Int)) 0))
    (= sumUnescapedFinState ((as const (Array Int Int)) 0))
    (= sumPendState ((as const (Array Int Int)) 0))
    (= sumPostCutoffUnescapedDep ((as const (Array Int Int)) 0))
    (= sumPostPendCutoffUnescapedDep ((as const (Array Int Int)) 0))
    (= escapedState ((as const (Array Int (Array Int Bool))) ((as const (Array Int Bool)) false)))
    (= finStateSnap ((as const (Array Int (Array Int Int))) ((as const (Array Int Int)) 0)))
    (= pendStateSnap ((as const (Array Int (Array Int Int))) ((as const (Array Int Int)) 0)))
    (= l2Avail ((as const (Array Int (Array Int Int))) ((as const (Array Int Int)) 0)))
    (= depExists ((as const (Array Int Bool)) false))
    (= depRollup ((as const (Array Int Int)) r_a))
    (= depUser ((as const (Array Int Int)) 0))
    (= depAmount ((as const (Array Int Int)) 0))
    (= depHeight ((as const (Array Int Int)) 0))
    (= depCredited ((as const (Array Int Bool)) false))
    (= depEscaped ((as const (Array Int Bool)) false))
    (= settleStatus ((as const (Array Int Int)) SS_NONE))
    (= settleRollup ((as const (Array Int Int)) r_a))
    (= wdStatus ((as const (Array Int Int)) WS_NONE))
    (= wdRollup ((as const (Array Int Int)) r_a))
    (= wdUser ((as const (Array Int Int)) 0))
    (= wdSettle ((as const (Array Int Int)) 0))
    (= wdAmount ((as const (Array Int Int)) 0))
    (= wdL1Claimed ((as const (Array Int Bool)) false))
    (= wdInflatedClaim ((as const (Array Int Bool)) false))
  )
)

(define-fun FrameAll () Bool
  (and
    (= l1H_p l1H) (= vaultBal_p vaultBal) (= restLocked_p restLocked)
    (= rollupLocked_p rollupLocked) (= rollupStatus_p rollupStatus)
    (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
    (= pendingSettle_p pendingSettle) (= pendCoveredH_p pendCoveredH)
    (= pendOverflowFraud_p pendOverflowFraud)
    (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
    (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
    (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
    (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
    (= sumPendWd_p sumPendWd) (= sumUnescapedFinState_p sumUnescapedFinState)
    (= sumPendState_p sumPendState)
    (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
    (= sumPostPendCutoffUnescapedDep_p sumPostPendCutoffUnescapedDep)
    (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
    (= pendStateSnap_p pendStateSnap) (= l2Avail_p l2Avail)
    (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
    (= depAmount_p depAmount) (= depHeight_p depHeight)
    (= depCredited_p depCredited) (= depEscaped_p depEscaped)
    (= settleStatus_p settleStatus) (= settleRollup_p settleRollup)
    (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
    (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
    (= wdL1Claimed_p wdL1Claimed) (= wdInflatedClaim_p wdInflatedClaim)
  )
)

; ---------------------------------------------------------------------------
; Honest Transitions T1..T16
; ---------------------------------------------------------------------------

(define-fun T1_AdvanceL1Height () Bool
  (and
    (= l1H_p (+ l1H 1))
    (= vaultBal_p vaultBal) (= restLocked_p restLocked)
    (= rollupLocked_p rollupLocked) (= rollupStatus_p rollupStatus)
    (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
    (= pendingSettle_p pendingSettle) (= pendCoveredH_p pendCoveredH)
    (= pendOverflowFraud_p pendOverflowFraud)
    (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
    (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
    (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
    (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
    (= sumPendWd_p sumPendWd) (= sumUnescapedFinState_p sumUnescapedFinState)
    (= sumPendState_p sumPendState)
    (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
    (= sumPostPendCutoffUnescapedDep_p sumPostPendCutoffUnescapedDep)
    (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
    (= pendStateSnap_p pendStateSnap) (= l2Avail_p l2Avail)
    (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
    (= depAmount_p depAmount) (= depHeight_p depHeight)
    (= depCredited_p depCredited) (= depEscaped_p depEscaped)
    (= settleStatus_p settleStatus) (= settleRollup_p settleRollup)
    (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
    (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
    (= wdL1Claimed_p wdL1Claimed) (= wdInflatedClaim_p wdInflatedClaim)
  )
)

(define-fun T2_L1Deposit ((d Int) (u Int) (amt Int)) Bool
  (and
    (= (select rollupStatus r_a) ST_ACTIVE)
    (>= l1H 1)
    (> amt 0)
    (not (select depExists d))
    (= l1H_p l1H)
    (= vaultBal_p (+ vaultBal amt))
    (= restLocked_p restLocked)
    (= rollupLocked_p (store rollupLocked r_a (+ (select rollupLocked r_a) amt)))
    (= rollupStatus_p rollupStatus)
    (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
    (= pendingSettle_p pendingSettle) (= pendCoveredH_p pendCoveredH)
    (= pendOverflowFraud_p pendOverflowFraud)
    (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
    (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
    (= sumTotalDeposits_p (store sumTotalDeposits r_a (+ (select sumTotalDeposits r_a) amt)))
    (= sumUncreditedDeposits_p (store sumUncreditedDeposits r_a (+ (select sumUncreditedDeposits r_a) amt)))
    (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
    (= sumPendWd_p sumPendWd) (= sumUnescapedFinState_p sumUnescapedFinState)
    (= sumPendState_p sumPendState)
    (= sumPostCutoffUnescapedDep_p
       (store sumPostCutoffUnescapedDep r_a (+ (select sumPostCutoffUnescapedDep r_a) amt)))
    (= sumPostPendCutoffUnescapedDep_p
       (ite (= (select pendingSettle r_a) NoSettlement)
            sumPostPendCutoffUnescapedDep
            (store sumPostPendCutoffUnescapedDep r_a (+ (select sumPostPendCutoffUnescapedDep r_a) amt))))
    (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
    (= pendStateSnap_p pendStateSnap) (= l2Avail_p l2Avail)
    (= depExists_p (store depExists d true))
    (= depRollup_p (store depRollup d r_a))
    (= depUser_p (store depUser d u))
    (= depAmount_p (store depAmount d amt))
    (= depHeight_p (store depHeight d l1H))
    (= depCredited_p (store depCredited d false))
    (= depEscaped_p (store depEscaped d false))
    (= settleStatus_p settleStatus) (= settleRollup_p settleRollup)
    (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
    (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
    (= wdL1Claimed_p wdL1Claimed) (= wdInflatedClaim_p wdInflatedClaim)
  )
)

(define-fun T3_HostileFeeOnTransferRevert ((d Int) (nomAmt Int) (actualAmt Int)) Bool
  (and
    (= (select rollupStatus r_a) ST_ACTIVE)
    (>= l1H 1)
    (not (select depExists d))
    (> nomAmt actualAmt)
    (>= actualAmt 0)
    FrameAll
  )
)

(define-fun T4_L2CreditDeposit ((d Int)) Bool
  (let ((amt (select depAmount d)) (u (select depUser d)))
    (and
      (select depExists d)
      (= (select depRollup d) r_a)
      (not (select depCredited d))
      (not (select depEscaped d))
      (= (select rollupStatus r_a) ST_ACTIVE)
      (<= amt (select sumUncreditedDeposits r_a))
      (<= (+ (select sumL2Avail r_a) (select l2Reserved r_a) amt) MaxSupply)
      (>= (select depHeight d) (select maxCreditedH r_a))
      (= l1H_p l1H) (= vaultBal_p vaultBal) (= restLocked_p restLocked)
      (= rollupLocked_p rollupLocked) (= rollupStatus_p rollupStatus)
      (= lastFinCoveredH_p lastFinCoveredH)
      (= maxCreditedH_p (store maxCreditedH r_a (ite (> (select depHeight d) (select maxCreditedH r_a)) (select depHeight d) (select maxCreditedH r_a))))
      (= pendingSettle_p pendingSettle) (= pendCoveredH_p pendCoveredH)
      (= pendOverflowFraud_p pendOverflowFraud)
      (= sumL2Avail_p (store sumL2Avail r_a (+ (select sumL2Avail r_a) amt)))
      (= l2Reserved_p l2Reserved) (= l2Withdrawn_p l2Withdrawn)
      (= l2Minted_p (store l2Minted r_a (+ (select l2Minted r_a) amt)))
      (= sumTotalDeposits_p sumTotalDeposits)
      (= sumUncreditedDeposits_p (store sumUncreditedDeposits r_a (- (select sumUncreditedDeposits r_a) amt)))
      (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
      (= sumPendWd_p sumPendWd) (= sumUnescapedFinState_p sumUnescapedFinState)
      (= sumPendState_p sumPendState)
      (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
      (= sumPostPendCutoffUnescapedDep_p sumPostPendCutoffUnescapedDep)
      (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
      (= pendStateSnap_p pendStateSnap)
      (= l2Avail_p (store l2Avail r_a (store (select l2Avail r_a) u (+ (select (select l2Avail r_a) u) amt))))
      (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
      (= depAmount_p depAmount) (= depHeight_p depHeight)
      (= depCredited_p (store depCredited d true))
      (= depEscaped_p depEscaped)
      (= settleStatus_p settleStatus) (= settleRollup_p settleRollup)
      (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
      (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
      (= wdL1Claimed_p wdL1Claimed) (= wdInflatedClaim_p wdInflatedClaim)
    )
  )
)

(define-fun T5_L2Transfer ((u1 Int) (u2 Int) (amt Int)) Bool
  (and
    (= (select rollupStatus r_a) ST_ACTIVE)
    (not (= u1 u2))
    (> amt 0)
    (>= (select (select l2Avail r_a) u1) amt)
    (= l1H_p l1H) (= vaultBal_p vaultBal) (= restLocked_p restLocked)
    (= rollupLocked_p rollupLocked) (= rollupStatus_p rollupStatus)
    (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
    (= pendingSettle_p pendingSettle) (= pendCoveredH_p pendCoveredH)
    (= pendOverflowFraud_p pendOverflowFraud)
    (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
    (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
    (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
    (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
    (= sumPendWd_p sumPendWd) (= sumUnescapedFinState_p sumUnescapedFinState)
    (= sumPendState_p sumPendState)
    (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
    (= sumPostPendCutoffUnescapedDep_p sumPostPendCutoffUnescapedDep)
    (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
    (= pendStateSnap_p pendStateSnap)
    (= l2Avail_p (store l2Avail r_a
        (store (store (select l2Avail r_a) u1 (- (select (select l2Avail r_a) u1) amt))
               u2 (+ (select (select l2Avail r_a) u2) amt))))
    (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
    (= depAmount_p depAmount) (= depHeight_p depHeight)
    (= depCredited_p depCredited) (= depEscaped_p depEscaped)
    (= settleStatus_p settleStatus) (= settleRollup_p settleRollup)
    (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
    (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
    (= wdL1Claimed_p wdL1Claimed) (= wdInflatedClaim_p wdInflatedClaim)
  )
)

(define-fun T6_L2WithdrawEscrow ((w Int) (u Int) (s Int) (amt Int)) Bool
  (and
    (= (select rollupStatus r_a) ST_ACTIVE)
    (= (select wdStatus w) WS_NONE)
    (>= s 0)
    (= (select settleStatus s) SS_NONE)
    (forall ((w2 Int))
      (=> (and (not (= (select wdStatus w2) WS_NONE)) (= (select wdSettle w2) s))
          (= (select wdRollup w2) r_a)))
    (> amt 0)
    (>= (select (select l2Avail r_a) u) amt)
    (<= amt (select sumL2Avail r_a))
    (= l1H_p l1H) (= vaultBal_p vaultBal) (= restLocked_p restLocked)
    (= rollupLocked_p rollupLocked) (= rollupStatus_p rollupStatus)
    (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
    (= pendingSettle_p pendingSettle) (= pendCoveredH_p pendCoveredH)
    (= pendOverflowFraud_p pendOverflowFraud)
    (= sumL2Avail_p (store sumL2Avail r_a (- (select sumL2Avail r_a) amt)))
    (= l2Reserved_p (store l2Reserved r_a (+ (select l2Reserved r_a) amt)))
    (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
    (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
    (= sumUnclaimedFinWd_p sumUnclaimedFinWd)
    (= sumUnclaimedAllWd_p (store sumUnclaimedAllWd r_a (+ (select sumUnclaimedAllWd r_a) amt)))
    (= sumPendWd_p sumPendWd) (= sumUnescapedFinState_p sumUnescapedFinState)
    (= sumPendState_p sumPendState)
    (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
    (= sumPostPendCutoffUnescapedDep_p sumPostPendCutoffUnescapedDep)
    (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
    (= pendStateSnap_p pendStateSnap)
    (= l2Avail_p (store l2Avail r_a (store (select l2Avail r_a) u (- (select (select l2Avail r_a) u) amt))))
    (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
    (= depAmount_p depAmount) (= depHeight_p depHeight)
    (= depCredited_p depCredited) (= depEscaped_p depEscaped)
    (= settleStatus_p settleStatus) (= settleRollup_p settleRollup)
    (= wdStatus_p (store wdStatus w WS_ESCROWED))
    (= wdRollup_p (store wdRollup w r_a))
    (= wdUser_p (store wdUser w u))
    (= wdSettle_p (store wdSettle w s))
    (= wdAmount_p (store wdAmount w amt))
    (= wdL1Claimed_p (store wdL1Claimed w false))
    (= wdInflatedClaim_p (store wdInflatedClaim w false))
  )
)

(define-fun T7_AnchorV3 ((s Int) (sWd Int)) Bool
  (let ((covH (select maxCreditedH r_a)))
    (and
      (= (select rollupStatus r_a) ST_ACTIVE)
      (= (select pendingSettle r_a) NoSettlement)
      (>= s 0)
      (= (select settleStatus s) SS_NONE)
      (>= covH (select lastFinCoveredH r_a))
      (or (= covH 0) (< covH l1H))
      (forall ((d Int))
        (=> (and (select depExists d) (= (select depRollup d) r_a) (<= (select depHeight d) covH))
            (select depCredited d)))
      (forall ((w Int))
        (=> (and (not (= (select wdStatus w) WS_NONE)) (= (select wdSettle w) s))
            (= (select wdRollup w) r_a)))
      (>= sWd 0)
      (<= sWd (- (select sumUnclaimedAllWd r_a) (select sumUnclaimedFinWd r_a)))
      (= l1H_p l1H) (= vaultBal_p vaultBal) (= restLocked_p restLocked)
      (= rollupLocked_p rollupLocked) (= rollupStatus_p rollupStatus)
      (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
      (= pendingSettle_p (store pendingSettle r_a s))
      (= pendCoveredH_p (store pendCoveredH r_a covH))
      (= pendOverflowFraud_p (store pendOverflowFraud r_a false))
      (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
      (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
      (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
      (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
      (= sumPendWd_p (store sumPendWd r_a sWd))
      (= sumUnescapedFinState_p sumUnescapedFinState)
      (= sumPendState_p (store sumPendState r_a (select sumL2Avail r_a)))
      (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
      (= sumPostPendCutoffUnescapedDep_p (store sumPostPendCutoffUnescapedDep r_a (select sumUncreditedDeposits r_a)))
      (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
      (= pendStateSnap_p (store pendStateSnap r_a (select l2Avail r_a)))
      (= l2Avail_p l2Avail)
      (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
      (= depAmount_p depAmount) (= depHeight_p depHeight)
      (= depCredited_p depCredited) (= depEscaped_p depEscaped)
      (= settleStatus_p (store settleStatus s SS_PENDING))
      (= settleRollup_p (store settleRollup s r_a))
      (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
      (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
      (= wdL1Claimed_p wdL1Claimed) (= wdInflatedClaim_p wdInflatedClaim)
    )
  )
)

(define-fun T8_AnchorV3Overflow ((s Int) (w Int) (sWd Int)) Bool
  (and
    (= (select rollupStatus r_a) ST_ACTIVE)
    (= (select pendingSettle r_a) NoSettlement)
    (>= s 0)
    (= (select settleStatus s) SS_NONE)
    (= (select wdStatus w) WS_ESCROWED)
    (= (select wdRollup w) r_a)
    (= (select wdSettle w) s)
    (forall ((w2 Int))
      (=> (and (not (= (select wdStatus w2) WS_NONE)) (= (select wdSettle w2) s))
          (= (select wdRollup w2) r_a)))
    (> (select rollupLocked r_a) 0)
    (>= sWd 0)
    (<= sWd (- (select sumUnclaimedAllWd r_a) (select sumUnclaimedFinWd r_a)))
    (= l1H_p l1H) (= vaultBal_p vaultBal) (= restLocked_p restLocked)
    (= rollupLocked_p rollupLocked) (= rollupStatus_p rollupStatus)
    (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
    (= pendingSettle_p (store pendingSettle r_a s))
    (= pendCoveredH_p (store pendCoveredH r_a (select lastFinCoveredH r_a)))
    (= pendOverflowFraud_p (store pendOverflowFraud r_a true))
    (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
    (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
    (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
    (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
    (= sumPendWd_p (store sumPendWd r_a sWd))
    (= sumUnescapedFinState_p sumUnescapedFinState)
    (= sumPendState_p (store sumPendState r_a 0))
    (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
    (= sumPostPendCutoffUnescapedDep_p (store sumPostPendCutoffUnescapedDep r_a (select sumPostCutoffUnescapedDep r_a)))
    (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
    (= pendStateSnap_p (store pendStateSnap r_a ((as const (Array Int Int)) 0)))
    (= l2Avail_p l2Avail)
    (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
    (= depAmount_p depAmount) (= depHeight_p depHeight)
    (= depCredited_p depCredited) (= depEscaped_p depEscaped)
    (= settleStatus_p (store settleStatus s SS_PENDING))
    (= settleRollup_p (store settleRollup s r_a))
    (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
    (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
    (= wdL1Claimed_p wdL1Claimed)
    (= wdInflatedClaim_p (store wdInflatedClaim w true))
  )
)

(define-fun T9_SlashOverflow () Bool
  (let ((s (select pendingSettle r_a)))
    (and
      (not (= s NoSettlement))
      (select pendOverflowFraud r_a)
      (= (select settleStatus s) SS_PENDING)
      (= l1H_p l1H) (= vaultBal_p vaultBal) (= restLocked_p restLocked)
      (= rollupLocked_p rollupLocked) (= rollupStatus_p rollupStatus)
      (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
      (= pendingSettle_p (store pendingSettle r_a NoSettlement))
      (= pendCoveredH_p (store pendCoveredH r_a 0))
      (= pendOverflowFraud_p (store pendOverflowFraud r_a false))
      (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
      (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
      (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
      (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
      (= sumPendWd_p (store sumPendWd r_a 0))
      (= sumUnescapedFinState_p sumUnescapedFinState)
      (= sumPendState_p (store sumPendState r_a 0))
      (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
      (= sumPostPendCutoffUnescapedDep_p (store sumPostPendCutoffUnescapedDep r_a 0))
      (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
      (= pendStateSnap_p (store pendStateSnap r_a ((as const (Array Int Int)) 0)))
      (= l2Avail_p l2Avail)
      (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
      (= depAmount_p depAmount) (= depHeight_p depHeight)
      (= depCredited_p depCredited) (= depEscaped_p depEscaped)
      (= settleStatus_p (store settleStatus s SS_SLASHED))
      (= settleRollup_p settleRollup)
      (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
      (= wdSettle_p wdSettle) (= wdAmount_p wdAmount) (= wdL1Claimed_p wdL1Claimed)
      (forall ((w Int))
        (= (select wdInflatedClaim_p w)
           (ite (= (select wdSettle w) s) false (select wdInflatedClaim w))))
    )
  )
)

(define-fun T10_L2RefundSlashed ((w Int)) Bool
  (let ((u (select wdUser w)) (amt (select wdAmount w)))
    (and
      (= (select wdRollup w) r_a)
      (= (select wdStatus w) WS_ESCROWED)
      (= (select settleStatus (select wdSettle w)) SS_SLASHED)
      (not (select wdL1Claimed w))
      (<= amt (select l2Reserved r_a))
      (<= amt (- (- (select sumUnclaimedAllWd r_a) (select sumUnclaimedFinWd r_a)) (select sumPendWd r_a)))
      (= l1H_p l1H) (= vaultBal_p vaultBal) (= restLocked_p restLocked)
      (= rollupLocked_p rollupLocked) (= rollupStatus_p rollupStatus)
      (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
      (= pendingSettle_p pendingSettle) (= pendCoveredH_p pendCoveredH)
      (= pendOverflowFraud_p pendOverflowFraud)
      (= sumL2Avail_p (store sumL2Avail r_a (+ (select sumL2Avail r_a) amt)))
      (= l2Reserved_p (store l2Reserved r_a (- (select l2Reserved r_a) amt)))
      (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
      (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
      (= sumUnclaimedFinWd_p sumUnclaimedFinWd)
      (= sumUnclaimedAllWd_p (store sumUnclaimedAllWd r_a (- (select sumUnclaimedAllWd r_a) amt)))
      (= sumPendWd_p sumPendWd) (= sumUnescapedFinState_p sumUnescapedFinState)
      (= sumPendState_p sumPendState)
      (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
      (= sumPostPendCutoffUnescapedDep_p sumPostPendCutoffUnescapedDep)
      (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
      (= pendStateSnap_p pendStateSnap)
      (= l2Avail_p (store l2Avail r_a (store (select l2Avail r_a) u (+ (select (select l2Avail r_a) u) amt))))
      (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
      (= depAmount_p depAmount) (= depHeight_p depHeight)
      (= depCredited_p depCredited) (= depEscaped_p depEscaped)
      (= settleStatus_p settleStatus) (= settleRollup_p settleRollup)
      (= wdStatus_p (store wdStatus w WS_REFUNDED))
      (= wdRollup_p wdRollup) (= wdUser_p wdUser) (= wdSettle_p wdSettle)
      (= wdAmount_p wdAmount) (= wdL1Claimed_p wdL1Claimed)
      (= wdInflatedClaim_p (store wdInflatedClaim w false))
    )
  )
)

(define-fun T11_FinalizeV2 () Bool
  (let ((s (select pendingSettle r_a)))
    (and
      (= (select rollupStatus r_a) ST_ACTIVE)
      (not (= s NoSettlement))
      (= (select settleStatus s) SS_PENDING)
      (not (select pendOverflowFraud r_a))
      (= l1H_p l1H) (= vaultBal_p vaultBal) (= restLocked_p restLocked)
      (= rollupLocked_p rollupLocked) (= rollupStatus_p rollupStatus)
      (= lastFinCoveredH_p (store lastFinCoveredH r_a (select pendCoveredH r_a)))
      (= maxCreditedH_p maxCreditedH)
      (= pendingSettle_p (store pendingSettle r_a NoSettlement))
      (= pendCoveredH_p (store pendCoveredH r_a 0))
      (= pendOverflowFraud_p (store pendOverflowFraud r_a false))
      (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
      (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
      (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
      (= sumUnclaimedFinWd_p (store sumUnclaimedFinWd r_a (+ (select sumUnclaimedFinWd r_a) (select sumPendWd r_a))))
      (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
      (= sumPendWd_p (store sumPendWd r_a 0))
      (= sumUnescapedFinState_p (store sumUnescapedFinState r_a (select sumPendState r_a)))
      (= sumPendState_p (store sumPendState r_a 0))
      (= sumPostCutoffUnescapedDep_p (store sumPostCutoffUnescapedDep r_a (select sumPostPendCutoffUnescapedDep r_a)))
      (= sumPostPendCutoffUnescapedDep_p (store sumPostPendCutoffUnescapedDep r_a 0))
      (= escapedState_p escapedState)
      (= finStateSnap_p (store finStateSnap r_a (select pendStateSnap r_a)))
      (= pendStateSnap_p (store pendStateSnap r_a ((as const (Array Int Int)) 0)))
      (= l2Avail_p l2Avail)
      (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
      (= depAmount_p depAmount) (= depHeight_p depHeight)
      (= depCredited_p depCredited) (= depEscaped_p depEscaped)
      (= settleStatus_p (store settleStatus s SS_FINALIZED))
      (= settleRollup_p settleRollup)
      (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
      (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
      (= wdL1Claimed_p wdL1Claimed) (= wdInflatedClaim_p wdInflatedClaim)
    )
  )
)

; T12 actively reads wdInflatedClaim (matching TLA+ ClaimWithdrawalV3).
(define-fun T12_ClaimWithdrawalV3 ((w Int) (inflatedAmt Int)) Bool
  (let ((amt (select wdAmount w))
        (payAmt (ite (select wdInflatedClaim w) inflatedAmt (select wdAmount w))))
    (and
      (= (select wdRollup w) r_a)
      (not (= (select wdStatus w) WS_NONE))
      (not (= (select wdStatus w) WS_REFUNDED))
      (= (select settleStatus (select wdSettle w)) SS_FINALIZED)
      (not (select wdL1Claimed w))
      (> inflatedAmt amt)
      (<= amt (select sumUnclaimedFinWd r_a))
      (>= (select rollupLocked r_a) payAmt)
      (>= vaultBal payAmt)
      (= l1H_p l1H)
      (= vaultBal_p (- vaultBal payAmt))
      (= restLocked_p restLocked)
      (= rollupLocked_p (store rollupLocked r_a (- (select rollupLocked r_a) payAmt)))
      (= rollupStatus_p rollupStatus)
      (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
      (= pendingSettle_p pendingSettle) (= pendCoveredH_p pendCoveredH)
      (= pendOverflowFraud_p pendOverflowFraud)
      (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
      (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
      (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
      (= sumUnclaimedFinWd_p (store sumUnclaimedFinWd r_a (- (select sumUnclaimedFinWd r_a) amt)))
      (= sumUnclaimedAllWd_p (store sumUnclaimedAllWd r_a (- (select sumUnclaimedAllWd r_a) amt)))
      (= sumPendWd_p sumPendWd) (= sumUnescapedFinState_p sumUnescapedFinState)
      (= sumPendState_p sumPendState)
      (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
      (= sumPostPendCutoffUnescapedDep_p sumPostPendCutoffUnescapedDep)
      (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
      (= pendStateSnap_p pendStateSnap) (= l2Avail_p l2Avail)
      (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
      (= depAmount_p depAmount) (= depHeight_p depHeight)
      (= depCredited_p depCredited) (= depEscaped_p depEscaped)
      (= settleStatus_p settleStatus) (= settleRollup_p settleRollup)
      (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
      (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
      (= wdL1Claimed_p (store wdL1Claimed w true))
      (= wdInflatedClaim_p wdInflatedClaim)
    )
  )
)

(define-fun T13_L2ConfirmClaim ((w Int)) Bool
  (let ((amt (select wdAmount w)))
    (and
      (= (select wdRollup w) r_a)
      (= (select wdStatus w) WS_ESCROWED)
      (select wdL1Claimed w)
      (<= amt (select l2Reserved r_a))
      (= l1H_p l1H) (= vaultBal_p vaultBal) (= restLocked_p restLocked)
      (= rollupLocked_p rollupLocked) (= rollupStatus_p rollupStatus)
      (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
      (= pendingSettle_p pendingSettle) (= pendCoveredH_p pendCoveredH)
      (= pendOverflowFraud_p pendOverflowFraud)
      (= sumL2Avail_p sumL2Avail)
      (= l2Reserved_p (store l2Reserved r_a (- (select l2Reserved r_a) amt)))
      (= l2Withdrawn_p (store l2Withdrawn r_a (+ (select l2Withdrawn r_a) amt)))
      (= l2Minted_p l2Minted)
      (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
      (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
      (= sumPendWd_p sumPendWd) (= sumUnescapedFinState_p sumUnescapedFinState)
      (= sumPendState_p sumPendState)
      (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
      (= sumPostPendCutoffUnescapedDep_p sumPostPendCutoffUnescapedDep)
      (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
      (= pendStateSnap_p pendStateSnap) (= l2Avail_p l2Avail)
      (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
      (= depAmount_p depAmount) (= depHeight_p depHeight)
      (= depCredited_p depCredited) (= depEscaped_p depEscaped)
      (= settleStatus_p settleStatus) (= settleRollup_p settleRollup)
      (= wdStatus_p (store wdStatus w WS_CLAIMED))
      (= wdRollup_p wdRollup) (= wdUser_p wdUser) (= wdSettle_p wdSettle)
      (= wdAmount_p wdAmount) (= wdL1Claimed_p wdL1Claimed) (= wdInflatedClaim_p wdInflatedClaim)
    )
  )
)

(define-fun T14_FreezeEscapeHatch () Bool
  (let ((s (select pendingSettle r_a)))
    (and
      (= (select rollupStatus r_a) ST_ACTIVE)
      (= l1H_p l1H) (= vaultBal_p vaultBal) (= restLocked_p restLocked)
      (= rollupLocked_p rollupLocked)
      (= rollupStatus_p (store rollupStatus r_a ST_ESCAPE))
      (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
      (= pendingSettle_p (store pendingSettle r_a NoSettlement))
      (= pendCoveredH_p (store pendCoveredH r_a 0))
      (= pendOverflowFraud_p (store pendOverflowFraud r_a false))
      (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
      (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
      (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
      (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
      (= sumPendWd_p (store sumPendWd r_a 0))
      (= sumUnescapedFinState_p sumUnescapedFinState)
      (= sumPendState_p (store sumPendState r_a 0))
      (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
      (= sumPostPendCutoffUnescapedDep_p (store sumPostPendCutoffUnescapedDep r_a 0))
      (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
      (= pendStateSnap_p (store pendStateSnap r_a ((as const (Array Int Int)) 0)))
      (= l2Avail_p l2Avail)
      (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
      (= depAmount_p depAmount) (= depHeight_p depHeight)
      (= depCredited_p depCredited) (= depEscaped_p depEscaped)
      (= settleStatus_p (ite (= s NoSettlement) settleStatus (store settleStatus s SS_SLASHED)))
      (= settleRollup_p settleRollup)
      (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
      (= wdSettle_p wdSettle) (= wdAmount_p wdAmount) (= wdL1Claimed_p wdL1Claimed)
      (forall ((w Int))
        (= (select wdInflatedClaim_p w)
           (ite (and (not (= s NoSettlement)) (= (select wdSettle w) s))
                false
                (select wdInflatedClaim w))))
    )
  )
)

(define-fun T15_EscapeStateV3 ((u Int)) Bool
  (let ((amt (select (select finStateSnap r_a) u)))
    (and
      (= (select rollupStatus r_a) ST_ESCAPE)
      (not (select (select escapedState r_a) u))
      (> amt 0)
      (<= amt (select sumUnescapedFinState r_a))
      (>= (select rollupLocked r_a) amt)
      (>= vaultBal amt)
      (= l1H_p l1H)
      (= vaultBal_p (- vaultBal amt))
      (= restLocked_p restLocked)
      (= rollupLocked_p (store rollupLocked r_a (- (select rollupLocked r_a) amt)))
      (= rollupStatus_p rollupStatus)
      (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
      (= pendingSettle_p pendingSettle) (= pendCoveredH_p pendCoveredH)
      (= pendOverflowFraud_p pendOverflowFraud)
      (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
      (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
      (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
      (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
      (= sumPendWd_p sumPendWd)
      (= sumUnescapedFinState_p (store sumUnescapedFinState r_a (- (select sumUnescapedFinState r_a) amt)))
      (= sumPendState_p sumPendState)
      (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
      (= sumPostPendCutoffUnescapedDep_p sumPostPendCutoffUnescapedDep)
      (= escapedState_p (store escapedState r_a (store (select escapedState r_a) u true)))
      (= finStateSnap_p finStateSnap) (= pendStateSnap_p pendStateSnap) (= l2Avail_p l2Avail)
      (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
      (= depAmount_p depAmount) (= depHeight_p depHeight)
      (= depCredited_p depCredited) (= depEscaped_p depEscaped)
      (= settleStatus_p settleStatus) (= settleRollup_p settleRollup)
      (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
      (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
      (= wdL1Claimed_p wdL1Claimed) (= wdInflatedClaim_p wdInflatedClaim)
    )
  )
)

(define-fun T16_EscapeDepositV3 ((d Int)) Bool
  (let ((amt (select depAmount d)))
    (and
      (select depExists d)
      (= (select depRollup d) r_a)
      (= (select rollupStatus r_a) ST_ESCAPE)
      (not (select depEscaped d))
      (> (select depHeight d) (select lastFinCoveredH r_a))
      (<= amt (select sumPostCutoffUnescapedDep r_a))
      (>= (select rollupLocked r_a) amt)
      (>= vaultBal amt)
      (= l1H_p l1H)
      (= vaultBal_p (- vaultBal amt))
      (= restLocked_p restLocked)
      (= rollupLocked_p (store rollupLocked r_a (- (select rollupLocked r_a) amt)))
      (= rollupStatus_p rollupStatus)
      (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
      (= pendingSettle_p pendingSettle) (= pendCoveredH_p pendCoveredH)
      (= pendOverflowFraud_p pendOverflowFraud)
      (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
      (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
      (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
      (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
      (= sumPendWd_p sumPendWd) (= sumUnescapedFinState_p sumUnescapedFinState)
      (= sumPendState_p sumPendState)
      (= sumPostCutoffUnescapedDep_p
         (store sumPostCutoffUnescapedDep r_a (- (select sumPostCutoffUnescapedDep r_a) amt)))
      (= sumPostPendCutoffUnescapedDep_p sumPostPendCutoffUnescapedDep)
      (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
      (= pendStateSnap_p pendStateSnap) (= l2Avail_p l2Avail)
      (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
      (= depAmount_p depAmount) (= depHeight_p depHeight) (= depCredited_p depCredited)
      (= depEscaped_p (store depEscaped d true))
      (= settleStatus_p settleStatus) (= settleRollup_p settleRollup)
      (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
      (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
      (= wdL1Claimed_p wdL1Claimed) (= wdInflatedClaim_p wdInflatedClaim)
    )
  )
)

; ---------------------------------------------------------------------------
; Full-Frame Single-Mutation Transition Definitions (ZERO Free Post-State Indices)
; ---------------------------------------------------------------------------

; M1 Mutant: identical to T7_AnchorV3 except sumPendState_p double-counts sumUnclaimedFinWd
(define-fun M1_T7_AnchorV3_C1OverlapMutant ((s Int) (sWd Int)) Bool
  (let ((covH (select maxCreditedH r_a)))
    (and
      (= (select rollupStatus r_a) ST_ACTIVE)
      (= (select pendingSettle r_a) NoSettlement)
      (>= s 0)
      (= (select settleStatus s) SS_NONE)
      (>= covH (select lastFinCoveredH r_a))
      (or (= covH 0) (< covH l1H))
      (forall ((d Int))
        (=> (and (select depExists d) (= (select depRollup d) r_a) (<= (select depHeight d) covH))
            (select depCredited d)))
      (forall ((w Int))
        (=> (and (not (= (select wdStatus w) WS_NONE)) (= (select wdSettle w) s))
            (= (select wdRollup w) r_a)))
      (>= sWd 0)
      (<= sWd (- (select sumUnclaimedAllWd r_a) (select sumUnclaimedFinWd r_a)))
      (= l1H_p l1H) (= vaultBal_p vaultBal) (= restLocked_p restLocked)
      (= rollupLocked_p rollupLocked) (= rollupStatus_p rollupStatus)
      (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
      (= pendingSettle_p (store pendingSettle r_a s))
      (= pendCoveredH_p (store pendCoveredH r_a covH))
      (= pendOverflowFraud_p (store pendOverflowFraud r_a false))
      (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
      (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
      (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
      (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
      (= sumPendWd_p (store sumPendWd r_a sWd))
      (= sumUnescapedFinState_p sumUnescapedFinState)
      ; MUTATION: erroneously includes sumUnclaimedFinWd in sumPendState_p
      (= sumPendState_p (store sumPendState r_a (+ (select sumL2Avail r_a) (select sumUnclaimedFinWd r_a))))
      (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
      (= sumPostPendCutoffUnescapedDep_p (store sumPostPendCutoffUnescapedDep r_a (select sumUncreditedDeposits r_a)))
      (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
      (= pendStateSnap_p (store pendStateSnap r_a (select l2Avail r_a)))
      (= l2Avail_p l2Avail)
      (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
      (= depAmount_p depAmount) (= depHeight_p depHeight)
      (= depCredited_p depCredited) (= depEscaped_p depEscaped)
      (= settleStatus_p (store settleStatus s SS_PENDING))
      (= settleRollup_p (store settleRollup s r_a))
      (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
      (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
      (= wdL1Claimed_p wdL1Claimed) (= wdInflatedClaim_p wdInflatedClaim)
    )
  )
)

; M2 Mutant: identical to T16_EscapeDepositV3 except >= allows escaping depHeight == lastFinCoveredH
(define-fun M2_T16_EscapeDepositV3_LeqMutant ((d Int)) Bool
  (let ((amt (select depAmount d)))
    (and
      (select depExists d)
      (= (select depRollup d) r_a)
      (= (select rollupStatus r_a) ST_ESCAPE)
      (not (select depEscaped d))
      ; MUTATION: >= instead of >; deposits at == lastFinCoveredH are NOT in sumPostCutoffUnescapedDep
      (>= (select depHeight d) (select lastFinCoveredH r_a))
      (=> (> (select depHeight d) (select lastFinCoveredH r_a))
          (<= amt (select sumPostCutoffUnescapedDep r_a)))
      (>= (select rollupLocked r_a) amt)
      (>= vaultBal amt)
      (= l1H_p l1H)
      (= vaultBal_p (- vaultBal amt))
      (= restLocked_p restLocked)
      (= rollupLocked_p (store rollupLocked r_a (- (select rollupLocked r_a) amt)))
      (= rollupStatus_p rollupStatus)
      (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
      (= pendingSettle_p pendingSettle) (= pendCoveredH_p pendCoveredH)
      (= pendOverflowFraud_p pendOverflowFraud)
      (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
      (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
      (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
      (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
      (= sumPendWd_p sumPendWd) (= sumUnescapedFinState_p sumUnescapedFinState)
      (= sumPendState_p sumPendState)
      (= sumPostCutoffUnescapedDep_p
         (ite (> (select depHeight d) (select lastFinCoveredH r_a))
              (store sumPostCutoffUnescapedDep r_a (- (select sumPostCutoffUnescapedDep r_a) amt))
              sumPostCutoffUnescapedDep))
      (= sumPostPendCutoffUnescapedDep_p sumPostPendCutoffUnescapedDep)
      (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
      (= pendStateSnap_p pendStateSnap) (= l2Avail_p l2Avail)
      (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
      (= depAmount_p depAmount) (= depHeight_p depHeight) (= depCredited_p depCredited)
      (= depEscaped_p (store depEscaped d true))
      (= settleStatus_p settleStatus) (= settleRollup_p settleRollup)
      (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
      (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
      (= wdL1Claimed_p wdL1Claimed) (= wdInflatedClaim_p wdInflatedClaim)
    )
  )
)

; M3 Mutant: identical to T12_ClaimWithdrawalV3 except omits (>= (select rollupLocked r_a) payAmt)
(define-fun M3_T12_ClaimWithdrawalV3_CrossRollupMutant ((w Int) (inflatedAmt Int)) Bool
  (let ((amt (select wdAmount w))
        (payAmt (ite (select wdInflatedClaim w) inflatedAmt (select wdAmount w))))
    (and
      (= (select wdRollup w) r_a)
      (not (= (select wdStatus w) WS_NONE))
      (not (= (select wdStatus w) WS_REFUNDED))
      (= (select settleStatus (select wdSettle w)) SS_FINALIZED)
      (not (select wdL1Claimed w))
      (> inflatedAmt amt)
      (<= amt (select sumUnclaimedFinWd r_a))
      ; MUTATION: checks only global vaultBal >= payAmt (omits rollupLocked[r_a] >= payAmt)
      (>= vaultBal payAmt)
      (= l1H_p l1H)
      (= vaultBal_p (- vaultBal payAmt))
      (= restLocked_p restLocked)
      (= rollupLocked_p (store rollupLocked r_a (- (select rollupLocked r_a) payAmt)))
      (= rollupStatus_p rollupStatus)
      (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
      (= pendingSettle_p pendingSettle) (= pendCoveredH_p pendCoveredH)
      (= pendOverflowFraud_p pendOverflowFraud)
      (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
      (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
      (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
      (= sumUnclaimedFinWd_p (store sumUnclaimedFinWd r_a (- (select sumUnclaimedFinWd r_a) amt)))
      (= sumUnclaimedAllWd_p (store sumUnclaimedAllWd r_a (- (select sumUnclaimedAllWd r_a) amt)))
      (= sumPendWd_p sumPendWd) (= sumUnescapedFinState_p sumUnescapedFinState)
      (= sumPendState_p sumPendState)
      (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
      (= sumPostPendCutoffUnescapedDep_p sumPostPendCutoffUnescapedDep)
      (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
      (= pendStateSnap_p pendStateSnap) (= l2Avail_p l2Avail)
      (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
      (= depAmount_p depAmount) (= depHeight_p depHeight)
      (= depCredited_p depCredited) (= depEscaped_p depEscaped)
      (= settleStatus_p settleStatus) (= settleRollup_p settleRollup)
      (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
      (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
      (= wdL1Claimed_p (store wdL1Claimed w true))
      (= wdInflatedClaim_p wdInflatedClaim)
    )
  )
)

; M4 Mutant: skips exact pre/post balance_of delta check on hostile fee-on-transfer deposit
(define-fun M4_T3_HostileFeeOnTransferMutant ((d Int) (u Int) (nomAmt Int) (actualAmt Int)) Bool
  (and
    (= (select rollupStatus r_a) ST_ACTIVE)
    (>= l1H 1)
    (not (select depExists d))
    (> nomAmt actualAmt)
    (>= actualAmt 0)
    (= l1H_p l1H)
    (= vaultBal_p (+ vaultBal actualAmt))
    (= restLocked_p restLocked)
    (= rollupLocked_p (store rollupLocked r_a (+ (select rollupLocked r_a) nomAmt)))
    (= rollupStatus_p rollupStatus)
    (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
    (= pendingSettle_p pendingSettle) (= pendCoveredH_p pendCoveredH)
    (= pendOverflowFraud_p pendOverflowFraud)
    (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
    (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
    (= sumTotalDeposits_p (store sumTotalDeposits r_a (+ (select sumTotalDeposits r_a) nomAmt)))
    (= sumUncreditedDeposits_p (store sumUncreditedDeposits r_a (+ (select sumUncreditedDeposits r_a) nomAmt)))
    (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
    (= sumPendWd_p sumPendWd) (= sumUnescapedFinState_p sumUnescapedFinState)
    (= sumPendState_p sumPendState)
    (= sumPostCutoffUnescapedDep_p
       (store sumPostCutoffUnescapedDep r_a (+ (select sumPostCutoffUnescapedDep r_a) nomAmt)))
    (= sumPostPendCutoffUnescapedDep_p
       (ite (= (select pendingSettle r_a) NoSettlement)
            sumPostPendCutoffUnescapedDep
            (store sumPostPendCutoffUnescapedDep r_a (+ (select sumPostPendCutoffUnescapedDep r_a) nomAmt))))
    (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
    (= pendStateSnap_p pendStateSnap) (= l2Avail_p l2Avail)
    (= depExists_p (store depExists d true))
    (= depRollup_p (store depRollup d r_a))
    (= depUser_p (store depUser d u))
    (= depAmount_p (store depAmount d nomAmt))
    (= depHeight_p (store depHeight d l1H))
    (= depCredited_p (store depCredited d false))
    (= depEscaped_p (store depEscaped d false))
    (= settleStatus_p settleStatus) (= settleRollup_p settleRollup)
    (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
    (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
    (= wdL1Claimed_p wdL1Claimed) (= wdInflatedClaim_p wdInflatedClaim)
  )
)

; M5 Mutant: identical to T7_AnchorV3 except allows covH <= l1H (same-height anchoring)
(define-fun M5_T7_AnchorV3_SameHeightMutant ((s Int) (sWd Int)) Bool
  (let ((covH (select maxCreditedH r_a)))
    (and
      (= (select rollupStatus r_a) ST_ACTIVE)
      (= (select pendingSettle r_a) NoSettlement)
      (>= s 0)
      (= (select settleStatus s) SS_NONE)
      (>= covH (select lastFinCoveredH r_a))
      ; MUTATION: <= instead of < allows covH == l1H >= 1
      (<= covH l1H)
      (forall ((d Int))
        (=> (and (select depExists d) (= (select depRollup d) r_a) (<= (select depHeight d) covH))
            (select depCredited d)))
      (forall ((w Int))
        (=> (and (not (= (select wdStatus w) WS_NONE)) (= (select wdSettle w) s))
            (= (select wdRollup w) r_a)))
      (>= sWd 0)
      (<= sWd (- (select sumUnclaimedAllWd r_a) (select sumUnclaimedFinWd r_a)))
      (= l1H_p l1H) (= vaultBal_p vaultBal) (= restLocked_p restLocked)
      (= rollupLocked_p rollupLocked) (= rollupStatus_p rollupStatus)
      (= lastFinCoveredH_p lastFinCoveredH) (= maxCreditedH_p maxCreditedH)
      (= pendingSettle_p (store pendingSettle r_a s))
      (= pendCoveredH_p (store pendCoveredH r_a covH))
      (= pendOverflowFraud_p (store pendOverflowFraud r_a false))
      (= sumL2Avail_p sumL2Avail) (= l2Reserved_p l2Reserved)
      (= l2Withdrawn_p l2Withdrawn) (= l2Minted_p l2Minted)
      (= sumTotalDeposits_p sumTotalDeposits) (= sumUncreditedDeposits_p sumUncreditedDeposits)
      (= sumUnclaimedFinWd_p sumUnclaimedFinWd) (= sumUnclaimedAllWd_p sumUnclaimedAllWd)
      (= sumPendWd_p (store sumPendWd r_a sWd))
      (= sumUnescapedFinState_p sumUnescapedFinState)
      (= sumPendState_p (store sumPendState r_a (select sumL2Avail r_a)))
      (= sumPostCutoffUnescapedDep_p sumPostCutoffUnescapedDep)
      (= sumPostPendCutoffUnescapedDep_p (store sumPostPendCutoffUnescapedDep r_a (select sumUncreditedDeposits r_a)))
      (= escapedState_p escapedState) (= finStateSnap_p finStateSnap)
      (= pendStateSnap_p (store pendStateSnap r_a (select l2Avail r_a)))
      (= l2Avail_p l2Avail)
      (= depExists_p depExists) (= depRollup_p depRollup) (= depUser_p depUser)
      (= depAmount_p depAmount) (= depHeight_p depHeight)
      (= depCredited_p depCredited) (= depEscaped_p depEscaped)
      (= settleStatus_p (store settleStatus s SS_PENDING))
      (= settleRollup_p (store settleRollup s r_a))
      (= wdStatus_p wdStatus) (= wdRollup_p wdRollup) (= wdUser_p wdUser)
      (= wdSettle_p wdSettle) (= wdAmount_p wdAmount)
      (= wdL1Claimed_p wdL1Claimed) (= wdInflatedClaim_p wdInflatedClaim)
    )
  )
)

; Symbolic transition parameters
(declare-const p_d Int)
(declare-const p_u Int)
(declare-const p_u2 Int)
(declare-const p_s Int)
(declare-const p_w Int)
(declare-const p_amt Int)
(declare-const p_actual Int)
(declare-const p_swd Int)
(declare-const p_inflated Int)

; Finite-support witness template used ONLY inside sat queries (narrowing a sat
; query strictly strengthens satisfiability: (W /\ P) sat => P sat).
(declare-const w_bal Int)
(declare-const w_res Int)
(declare-const w_wd Int)
(declare-const w_ucd Int)
(declare-const w_ufw Int)
(declare-const w_uaw Int)
(declare-const w_pw Int)
(declare-const w_fs Int)
(declare-const w_ps Int)
(declare-const w_pcd Int)
(declare-const w_ppd Int)
(declare-const w_rl_a Int)
(declare-const w_rl_b Int)
(declare-const w_td_a Int)
(declare-const w_td_b Int)
(declare-const w_ucd_b Int)
(declare-const w_rs_a Int)
(declare-const w_lfch Int)
(declare-const w_mch Int)
(declare-const w_pset Int)
(declare-const w_pch Int)
(declare-const w_pof Bool)
(declare-const w_esc_u Bool)
(declare-const w_de Bool)
(declare-const w_da Int)
(declare-const w_dh Int)
(declare-const w_dc Bool)
(declare-const w_desc Bool)
(declare-const w_ss Int)
(declare-const w_ws Int)
(declare-const w_wa Int)
(declare-const w_wcl Bool)
(declare-const w_winf Bool)

(define-fun WitnessSupport () Bool
  (and
    (>= MaxSupply 1000)
    (= r_a 0) (= r_b 1)
    (= p_d 0) (= p_u 0) (= p_u2 1) (= p_s 0) (= p_w 0)
    (= restLocked 0)
    (= rollupLocked (store (store ((as const (Array Int Int)) 0) r_a w_rl_a) r_b w_rl_b))
    (= rollupStatus (store ((as const (Array Int Int)) ST_ACTIVE) r_a w_rs_a))
    (= lastFinCoveredH (store ((as const (Array Int Int)) 0) r_a w_lfch))
    (= maxCreditedH (store ((as const (Array Int Int)) 0) r_a w_mch))
    (= pendingSettle (store ((as const (Array Int Int)) NoSettlement) r_a w_pset))
    (= pendCoveredH (store ((as const (Array Int Int)) 0) r_a w_pch))
    (= pendOverflowFraud (store ((as const (Array Int Bool)) false) r_a w_pof))
    (= sumL2Avail (store ((as const (Array Int Int)) 0) r_a w_bal))
    (= l2Reserved (store ((as const (Array Int Int)) 0) r_a w_res))
    (= l2Withdrawn (store ((as const (Array Int Int)) 0) r_a w_wd))
    (= l2Minted (store ((as const (Array Int Int)) 0) r_a (+ w_bal w_res w_wd)))
    (= sumTotalDeposits (store (store ((as const (Array Int Int)) 0) r_a w_td_a) r_b w_td_b))
    (= sumUncreditedDeposits (store (store ((as const (Array Int Int)) 0) r_a w_ucd) r_b w_ucd_b))
    (= sumUnclaimedFinWd (store ((as const (Array Int Int)) 0) r_a w_ufw))
    (= sumUnclaimedAllWd (store ((as const (Array Int Int)) 0) r_a w_uaw))
    (= sumPendWd (store ((as const (Array Int Int)) 0) r_a w_pw))
    (= sumUnescapedFinState (store ((as const (Array Int Int)) 0) r_a w_fs))
    (= sumPendState (store ((as const (Array Int Int)) 0) r_a w_ps))
    (= sumPostCutoffUnescapedDep (store ((as const (Array Int Int)) 0) r_a w_pcd))
    (= sumPostPendCutoffUnescapedDep (store ((as const (Array Int Int)) 0) r_a w_ppd))
    (= escapedState (store ((as const (Array Int (Array Int Bool))) ((as const (Array Int Bool)) false))
                           r_a (store ((as const (Array Int Bool)) false) p_u w_esc_u)))
    (= finStateSnap (store ((as const (Array Int (Array Int Int))) ((as const (Array Int Int)) 0))
                           r_a (store ((as const (Array Int Int)) 0) p_u w_fs)))
    (= pendStateSnap (store ((as const (Array Int (Array Int Int))) ((as const (Array Int Int)) 0))
                            r_a (store ((as const (Array Int Int)) 0) p_u w_ps)))
    (= l2Avail (store ((as const (Array Int (Array Int Int))) ((as const (Array Int Int)) 0))
                      r_a (store ((as const (Array Int Int)) 0) p_u w_bal)))
    (= depExists (store ((as const (Array Int Bool)) false) p_d w_de))
    (= depRollup ((as const (Array Int Int)) r_a))
    (= depUser ((as const (Array Int Int)) p_u))
    (= depAmount (store ((as const (Array Int Int)) 0) p_d w_da))
    (= depHeight (store ((as const (Array Int Int)) 0) p_d w_dh))
    (= depCredited (store ((as const (Array Int Bool)) false) p_d w_dc))
    (= depEscaped (store ((as const (Array Int Bool)) false) p_d w_desc))
    (= settleStatus (store ((as const (Array Int Int)) SS_NONE) p_s w_ss))
    (= settleRollup ((as const (Array Int Int)) r_a))
    (= wdStatus (store ((as const (Array Int Int)) WS_NONE) p_w w_ws))
    (= wdRollup ((as const (Array Int Int)) r_a))
    (= wdUser ((as const (Array Int Int)) p_u))
    (= wdSettle ((as const (Array Int Int)) p_s))
    (= wdAmount (store ((as const (Array Int Int)) 0) p_w w_wa))
    (= wdL1Claimed (store ((as const (Array Int Bool)) false) p_w w_wcl))
    (= wdInflatedClaim (store ((as const (Array Int Bool)) false) p_w w_winf))
  )
)

; ===========================================================================
; PART 1: NON-VACUITY / CONSISTENCY WITNESS CHECKS (19 OBLIGATIONS, ALL SAT)
; ===========================================================================

(echo "CHECK_SAT_INIT")
(push 1) (assert InitState) (check-sat) (pop 1)

(echo "CHECK_SAT_INDINV")
(push 1) (assert WitnessSupport) (assert IndInv) (check-sat) (pop 1)

(echo "CHECK_SAT_T1")
(push 1) (assert WitnessSupport) (assert IndInv) (assert T1_AdvanceL1Height) (check-sat) (pop 1)

(echo "CHECK_SAT_T2")
(push 1) (assert WitnessSupport) (assert IndInv) (assert (>= p_amt 250)) (assert (T2_L1Deposit p_d p_u p_amt)) (check-sat) (pop 1)

(echo "CHECK_SAT_T3")
(push 1) (assert WitnessSupport) (assert IndInv) (assert (T3_HostileFeeOnTransferRevert p_d p_amt p_actual)) (check-sat) (pop 1)

(echo "CHECK_SAT_T4")
(push 1) (assert WitnessSupport) (assert IndInv) (assert (T4_L2CreditDeposit p_d)) (check-sat) (pop 1)

(echo "CHECK_SAT_SUPPLY_CYCLING_ABOVE_MAX_SUPPLY")
(push 1)
(assert WitnessSupport)
(assert (= MaxSupply 1000))
(assert IndInv)
(assert (T4_L2CreditDeposit p_d))
(assert (> (select l2Minted_p r_a) MaxSupply))
(assert (<= (+ (select sumL2Avail_p r_a) (select l2Reserved_p r_a)) MaxSupply))
(check-sat)
(pop 1)

(echo "CHECK_SAT_T5")
(push 1) (assert WitnessSupport) (assert (= l1H 1)) (assert (= w_bal 100)) (assert (= p_amt 50)) (assert IndInv) (assert (T5_L2Transfer p_u p_u2 p_amt)) (check-sat) (pop 1)

(echo "CHECK_SAT_T6")
(push 1) (assert WitnessSupport) (assert IndInv) (assert (T6_L2WithdrawEscrow p_w p_u p_s p_amt)) (check-sat) (pop 1)

; Strengthened non-trivial T7 witness: covH >= 1 and sWd >= 1
(echo "CHECK_SAT_T7")
(push 1) (assert WitnessSupport) (assert IndInv) (assert (>= (select maxCreditedH r_a) 1)) (assert (>= p_swd 1)) (assert (T7_AnchorV3 p_s p_swd)) (check-sat) (pop 1)

(echo "CHECK_SAT_T8")
(push 1) (assert WitnessSupport) (assert IndInv) (assert (T8_AnchorV3Overflow p_s p_w p_swd)) (check-sat) (pop 1)

(echo "CHECK_SAT_T9")
(push 1) (assert WitnessSupport) (assert IndInv) (assert T9_SlashOverflow) (check-sat) (pop 1)

(echo "CHECK_SAT_T10")
(push 1) (assert WitnessSupport) (assert IndInv) (assert (T10_L2RefundSlashed p_w)) (check-sat) (pop 1)

(echo "CHECK_SAT_T11")
(push 1) (assert WitnessSupport) (assert IndInv) (assert T11_FinalizeV2) (check-sat) (pop 1)

(echo "CHECK_SAT_T12")
(push 1) (assert WitnessSupport) (assert IndInv) (assert (T12_ClaimWithdrawalV3 p_w p_inflated)) (check-sat) (pop 1)

(echo "CHECK_SAT_T13")
(push 1) (assert WitnessSupport) (assert IndInv) (assert (T13_L2ConfirmClaim p_w)) (check-sat) (pop 1)

; Strengthened non-trivial T14 witness: freezes an active PENDING settlement
(echo "CHECK_SAT_T14")
(push 1) (assert WitnessSupport) (assert IndInv) (assert (not (= (select pendingSettle r_a) NoSettlement))) (assert T14_FreezeEscapeHatch) (check-sat) (pop 1)

(echo "CHECK_SAT_T15")
(push 1) (assert WitnessSupport) (assert IndInv) (assert (T15_EscapeStateV3 p_u)) (check-sat) (pop 1)

(echo "CHECK_SAT_T16")
(push 1) (assert WitnessSupport) (assert IndInv) (assert (T16_EscapeDepositV3 p_d)) (check-sat) (pop 1)

; ===========================================================================
; PART 2: UNCONSTRAINED UNBOUNDED PROOFS (19 OBLIGATIONS, ALL UNSAT)
; ===========================================================================

(echo "PROOF_INITIATION")
(push 1) (assert InitState) (assert (not IndInv)) (check-sat) (pop 1)

(echo "PROOF_SAFETY_IMPLICATION")
(push 1) (assert IndInv) (assert (not SafetyOnly)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T1_AdvanceL1Height")
(push 1) (assert IndInv) (assert T1_AdvanceL1Height) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T2_L1Deposit")
(push 1) (assert IndInv) (assert (T2_L1Deposit p_d p_u p_amt)) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T3_HostileFeeOnTransferRevert")
(push 1) (assert IndInv) (assert (T3_HostileFeeOnTransferRevert p_d p_amt p_actual)) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T4_L2CreditDeposit")
(push 1) (assert IndInv) (assert (T4_L2CreditDeposit p_d)) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T5_L2Transfer")
(push 1) (assert IndInv) (assert (T5_L2Transfer p_u p_u2 p_amt)) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T6_L2WithdrawEscrow")
(push 1) (assert IndInv) (assert (T6_L2WithdrawEscrow p_w p_u p_s p_amt)) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T7_AnchorV3")
(push 1) (assert IndInv) (assert (T7_AnchorV3 p_s p_swd)) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T8_AnchorV3Overflow")
(push 1) (assert IndInv) (assert (T8_AnchorV3Overflow p_s p_w p_swd)) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T9_SlashOverflow")
(push 1) (assert IndInv) (assert T9_SlashOverflow) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T10_L2RefundSlashed")
(push 1) (assert IndInv) (assert (T10_L2RefundSlashed p_w)) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T11_FinalizeV2")
(push 1) (assert IndInv) (assert T11_FinalizeV2) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T12_ClaimWithdrawalV3")
(push 1) (assert IndInv) (assert (T12_ClaimWithdrawalV3 p_w p_inflated)) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T13_L2ConfirmClaim")
(push 1) (assert IndInv) (assert (T13_L2ConfirmClaim p_w)) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T14_FreezeEscapeHatch")
(push 1) (assert IndInv) (assert T14_FreezeEscapeHatch) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T15_EscapeStateV3")
(push 1) (assert IndInv) (assert (T15_EscapeStateV3 p_u)) (assert (not IndInvPrime)) (check-sat) (pop 1)

(echo "PROOF_CONSEC_T16_EscapeDepositV3")
(push 1) (assert IndInv) (assert (T16_EscapeDepositV3 p_d)) (assert (not IndInvPrime)) (check-sat) (pop 1)

; Watchtower-free Byzantine cross-rollup isolation proof: even when wdInflatedClaim[w] = true
; on a FINALIZED settlement (no watchtower), T12's per-rollup guard rollupLocked[r_a] >= payAmt
; preserves VaultSolvency and CrossRollupIsolation for ALL rollups (deleting the guard breaks this!).
(echo "PROOF_BYZANTINE_T12_CROSS_ROLLUP_ISOLATION")
(push 1)
(assert (VaultSolvencyAt vaultBal rollupLocked restLocked))
(assert (CrossRollupIsolationAt rollupLocked sumTotalDeposits))
(assert (select wdInflatedClaim p_w))
(assert (> (select wdAmount p_w) 0))
(assert (T12_ClaimWithdrawalV3 p_w p_inflated))
(assert (not (and (VaultSolvencyAt vaultBal_p rollupLocked_p restLocked_p)
                  (CrossRollupIsolationAt rollupLocked_p sumTotalDeposits_p))))
(check-sat)
(pop 1)

; ===========================================================================
; PART 3: 4 INDIVIDUAL STRENGTHENING ABLATIONS & 5 FULL-FRAME MUTANTS (9 SAT)
; ===========================================================================

; Ablation 1: omitting PendingEscapeSolvency breaks FinalizedEscapeSolvency under T11
(echo "NEGATIVE_ABLATION_1_OMIT_PENDING_SOLVENCY")
(push 1)
(assert WitnessSupport)
(assert SafetyOnly)
(assert (ActiveCustodyAt rollupStatus rollupLocked sumL2Avail sumUnclaimedAllWd sumUncreditedDeposits))
(assert (AggregateAndCutoffAt l1H rollupStatus lastFinCoveredH maxCreditedH
                              pendingSettle pendCoveredH pendOverflowFraud
                              sumTotalDeposits sumUncreditedDeposits
                              sumUnclaimedFinWd sumUnclaimedAllWd sumPendWd
                              sumUnescapedFinState sumPendState
                              sumPostCutoffUnescapedDep sumPostPendCutoffUnescapedDep
                              escapedState finStateSnap pendStateSnap l2Avail
                              depExists depRollup depHeight depCredited))
(assert (ItemsConsistencyAt l1H rollupStatus lastFinCoveredH maxCreditedH
                            pendingSettle pendOverflowFraud
                            depExists depRollup depAmount depHeight depCredited depEscaped
                            settleStatus settleRollup
                            wdStatus wdRollup wdSettle wdAmount wdL1Claimed wdInflatedClaim))
(assert T11_FinalizeV2)
(assert (not (FinalizedEscapeSolvencyAt rollupLocked_p sumUnescapedFinState_p sumUnclaimedFinWd_p sumPostCutoffUnescapedDep_p)))
(check-sat)
(pop 1)

; Ablation 2: omitting ActiveCustody breaks PendingEscapeSolvency under T7
(echo "NEGATIVE_ABLATION_2_OMIT_ACTIVE_CUSTODY")
(push 1)
(assert WitnessSupport)
(assert SafetyOnly)
(assert (PendingEscapeSolvencyAt rollupLocked pendingSettle pendOverflowFraud
                                 sumPendState sumUnclaimedFinWd sumPendWd sumPostPendCutoffUnescapedDep))
(assert (AggregateAndCutoffAt l1H rollupStatus lastFinCoveredH maxCreditedH
                              pendingSettle pendCoveredH pendOverflowFraud
                              sumTotalDeposits sumUncreditedDeposits
                              sumUnclaimedFinWd sumUnclaimedAllWd sumPendWd
                              sumUnescapedFinState sumPendState
                              sumPostCutoffUnescapedDep sumPostPendCutoffUnescapedDep
                              escapedState finStateSnap pendStateSnap l2Avail
                              depExists depRollup depHeight depCredited))
(assert (ItemsConsistencyAt l1H rollupStatus lastFinCoveredH maxCreditedH
                            pendingSettle pendOverflowFraud
                            depExists depRollup depAmount depHeight depCredited depEscaped
                            settleStatus settleRollup
                            wdStatus wdRollup wdSettle wdAmount wdL1Claimed wdInflatedClaim))
(assert (T7_AnchorV3 p_s p_swd))
(assert (not (PendingEscapeSolvencyAt rollupLocked_p pendingSettle_p pendOverflowFraud_p
                                      sumPendState_p sumUnclaimedFinWd_p sumPendWd_p sumPostPendCutoffUnescapedDep_p)))
(check-sat)
(pop 1)

; Ablation 3: omitting AggregateAndCutoff (strict lastFinCoveredH < l1H) breaks NoStrandedPostAnchorDeposit under T2
(echo "NEGATIVE_ABLATION_3_OMIT_CUTOFF_CONSISTENCY")
(push 1)
(assert WitnessSupport)
(assert SafetyOnly)
(assert (ActiveCustodyAt rollupStatus rollupLocked sumL2Avail sumUnclaimedAllWd sumUncreditedDeposits))
(assert (PendingEscapeSolvencyAt rollupLocked pendingSettle pendOverflowFraud
                                 sumPendState sumUnclaimedFinWd sumPendWd sumPostPendCutoffUnescapedDep))
(assert (ItemsConsistencyAt l1H rollupStatus lastFinCoveredH maxCreditedH
                            pendingSettle pendOverflowFraud
                            depExists depRollup depAmount depHeight depCredited depEscaped
                            settleStatus settleRollup
                            wdStatus wdRollup wdSettle wdAmount wdL1Claimed wdInflatedClaim))
(assert (T2_L1Deposit p_d p_u p_amt))
(assert (not (NoStrandedPostAnchorDepositAt lastFinCoveredH_p depExists_p depRollup_p depHeight_p depCredited_p)))
(check-sat)
(pop 1)

; Ablation 4: omitting ItemsConsistency (wdInflatedClaim => PENDING) breaks FinalizedEscapeSolvency under T12
(echo "NEGATIVE_ABLATION_4_OMIT_ITEMS_CONSISTENCY")
(push 1)
(assert WitnessSupport)
(assert SafetyOnly)
(assert (ActiveCustodyAt rollupStatus rollupLocked sumL2Avail sumUnclaimedAllWd sumUncreditedDeposits))
(assert (PendingEscapeSolvencyAt rollupLocked pendingSettle pendOverflowFraud
                                 sumPendState sumUnclaimedFinWd sumPendWd sumPostPendCutoffUnescapedDep))
(assert (AggregateAndCutoffAt l1H rollupStatus lastFinCoveredH maxCreditedH
                              pendingSettle pendCoveredH pendOverflowFraud
                              sumTotalDeposits sumUncreditedDeposits
                              sumUnclaimedFinWd sumUnclaimedAllWd sumPendWd
                              sumUnescapedFinState sumPendState
                              sumPostCutoffUnescapedDep sumPostPendCutoffUnescapedDep
                              escapedState finStateSnap pendStateSnap l2Avail
                              depExists depRollup depHeight depCredited))
(assert (> (select wdAmount p_w) 0))
(assert (T12_ClaimWithdrawalV3 p_w p_inflated))
(assert (not (FinalizedEscapeSolvencyAt rollupLocked_p sumUnescapedFinState_p sumUnclaimedFinWd_p sumPostCutoffUnescapedDep_p)))
(check-sat)
(pop 1)

; M1 Mutant (FULL FRAME): C1 overlap in M1_T7_AnchorV3_C1OverlapMutant breaks PendingEscapeSolvency at r_a
(echo "NEGATIVE_M1_C1_OVERLAP_BREAKS_PENDING_SOLVENCY")
(push 1)
(assert WitnessSupport)
(assert IndInv)
(assert (M1_T7_AnchorV3_C1OverlapMutant p_s p_swd))
(assert (not (PendingEscapeSolvencyAt rollupLocked_p pendingSettle_p pendOverflowFraud_p
                                      sumPendState_p sumUnclaimedFinWd_p sumPendWd_p sumPostPendCutoffUnescapedDep_p)))
(check-sat)
(pop 1)

; M2 Mutant (FULL FRAME): >= cutoff in M2_T16_EscapeDepositV3_LeqMutant breaks FinalizedEscapeSolvency at r_a
(echo "NEGATIVE_M2_CUTOFF_LEQ_BREAKS_ESCAPE_SOLVENCY")
(push 1)
(assert WitnessSupport)
(assert IndInv)
(assert (M2_T16_EscapeDepositV3_LeqMutant p_d))
(assert (not (FinalizedEscapeSolvencyAt rollupLocked_p sumUnescapedFinState_p sumUnclaimedFinWd_p sumPostCutoffUnescapedDep_p)))
(check-sat)
(pop 1)

; M3 Mutant (FULL FRAME): omitting rollupLocked[r_a] >= payAmt in M3_T12 breaks CrossRollupIsolation (watchtower-free)
(echo "NEGATIVE_M3_CROSS_ROLLUP_DRAINS_SIBLING_CUSTODY")
(push 1)
(assert WitnessSupport)
(assert (VaultSolvencyAt vaultBal rollupLocked restLocked))
(assert (CrossRollupIsolationAt rollupLocked sumTotalDeposits))
(assert (select wdInflatedClaim p_w))
(assert (> (select wdAmount p_w) 0))
(assert (M3_T12_ClaimWithdrawalV3_CrossRollupMutant p_w p_inflated))
(assert (not (CrossRollupIsolationAt rollupLocked_p sumTotalDeposits_p)))
(check-sat)
(pop 1)

; M4 Mutant (FULL FRAME): skipping balance_of delta in M4_T3 breaks VaultSolvency
(echo "NEGATIVE_M4_FEE_ON_TRANSFER_BREAKS_VAULT_SOLVENCY")
(push 1)
(assert WitnessSupport)
(assert IndInv)
(assert (M4_T3_HostileFeeOnTransferMutant p_d p_u p_amt p_actual))
(assert (not (VaultSolvencyAt vaultBal_p rollupLocked_p restLocked_p)))
(check-sat)
(pop 1)

; M5 Mutant (FULL FRAME): covH <= l1H in M5_T7 breaks strict cutoff invariant pendCoveredH < l1H
(echo "NEGATIVE_M5_SAME_HEIGHT_ANCHOR_BREAKS_CUTOFF_BOUND")
(push 1)
(assert WitnessSupport)
(assert IndInv)
(assert (M5_T7_AnchorV3_SameHeightMutant p_s p_swd))
(assert (not (or (= (select pendCoveredH_p r_a) 0) (< (select pendCoveredH_p r_a) l1H_p))))
(check-sat)
(pop 1)

; ===========================================================================
; PART 4: ANTI-SABOTAGE UNMUTATED CONTROLS (5 OBLIGATIONS, ALL MUST BE UNSAT)
; ===========================================================================
; Proves that replacing each mutated transition in M1..M5 with its honest
; transition under the EXACT SAME pre-state and frame turns EVERY query unsat
; (ruling out unconstrained post-state indices or vacuous mutant passes).

(echo "CONTROL_M1_UNMUTATED_IS_UNSAT")
(push 1)
(assert IndInv)
(assert (T7_AnchorV3 p_s p_swd))
(assert (not (PendingEscapeSolvencyAt rollupLocked_p pendingSettle_p pendOverflowFraud_p
                                      sumPendState_p sumUnclaimedFinWd_p sumPendWd_p sumPostPendCutoffUnescapedDep_p)))
(check-sat)
(pop 1)

(echo "CONTROL_M2_UNMUTATED_IS_UNSAT")
(push 1)
(assert IndInv)
(assert (T16_EscapeDepositV3 p_d))
(assert (not (FinalizedEscapeSolvencyAt rollupLocked_p sumUnescapedFinState_p sumUnclaimedFinWd_p sumPostCutoffUnescapedDep_p)))
(check-sat)
(pop 1)

(echo "CONTROL_M3_UNMUTATED_IS_UNSAT")
(push 1)
(assert (VaultSolvencyAt vaultBal rollupLocked restLocked))
(assert (CrossRollupIsolationAt rollupLocked sumTotalDeposits))
(assert (select wdInflatedClaim p_w))
(assert (> (select wdAmount p_w) 0))
(assert (T12_ClaimWithdrawalV3 p_w p_inflated))
(assert (not (CrossRollupIsolationAt rollupLocked_p sumTotalDeposits_p)))
(check-sat)
(pop 1)

(echo "CONTROL_M4_UNMUTATED_IS_UNSAT")
(push 1)
(assert IndInv)
(assert (T3_HostileFeeOnTransferRevert p_d p_amt p_actual))
(assert (not (VaultSolvencyAt vaultBal_p rollupLocked_p restLocked_p)))
(check-sat)
(pop 1)

(echo "CONTROL_M5_UNMUTATED_IS_UNSAT")
(push 1)
(assert IndInv)
(assert (T7_AnchorV3 p_s p_swd))
(assert (not (or (= (select pendCoveredH_p r_a) 0) (< (select pendCoveredH_p r_a) l1H_p))))
(check-sat)
(pop 1)
