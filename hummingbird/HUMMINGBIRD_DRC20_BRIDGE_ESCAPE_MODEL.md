# Hummingbird DRC-20 Bridge & Unilateral Escape Hatch Model

Formal specification and inductive proof suite for the height-gated Peregrine Layer-1 DRC-20 bridge vault, Hummingbird Layer-2 fixed-schema multi-asset supply cycling, and unilateral dead-sequencer escape hatch.

## 1. Files

- **TLA+ Specification:** [`HummingbirdDrc20BridgeEscape.tla`](HummingbirdDrc20BridgeEscape.tla)
- **Unbounded Symbolic Inductive Proof (SMT-LIB2):** [`HummingbirdDrc20BridgeEscapeInductive.smt2`](HummingbirdDrc20BridgeEscapeInductive.smt2)
- **Safe TLC Configurations (6):**
  - `HummingbirdDrc20BridgeEscapeInitiation.cfg` (base case `Init => IndInv`)
  - `HummingbirdDrc20BridgeEscapeConsecution.cfg` (2-rollup finite-state consecution `IndInv /\ Next => IndInv'`)
  - `HummingbirdDrc20BridgeEscapeConsecutionTwoUser.cfg` (2-user, `MaxSupply = 2` consecution)
  - `HummingbirdDrc20BridgeEscape.cfg` (full reachable BFS with supply cycling)
  - `HummingbirdDrc20BridgeEscapeCoexistence.cfg` (reachable BFS with simultaneous unescaped finalized state and unclaimed finalized withdrawals)
  - `HummingbirdDrc20BridgeEscapeByzantineIsolation.cfg` (cross-rollup custody isolation under `AssumeWatchtowerSlashesOverflow = FALSE`)
- **Adversarial Ablation & Mutant Configurations (6, each must fail at `State 2:` on its target invariant):**
  - `HummingbirdDrc20BridgeEscapeSafetyOnlyAblation.cfg` (`SafetyInvariant` without strengthening clauses is non-inductive)
  - `HummingbirdDrc20BridgeEscapeC1OverlapMutant.cfg` (re-crediting finalized-but-unclaimed withdrawals into the escape root violates `FinalizedEscapeSolvency`)
  - `HummingbirdDrc20BridgeEscapeCutoffMutant.cfg` (using `<=` instead of `>` for post-cutoff deposit refunds violates `FinalizedEscapeSolvency`)
  - `HummingbirdDrc20BridgeEscapeCrossRollupMutant.cfg` (removing per-rollup escrow debit guard violates `CrossRollupAssetIsolation`)
  - `HummingbirdDrc20BridgeEscapeFeeOnTransferMutant.cfg` (omitting exact vault balance delta enforcement violates `VaultSolvency`)
  - `HummingbirdDrc20BridgeEscapeSameHeightMutant.cfg` (allowing same-height anchoring `coveredL1Height == l1Height` violates `NoStrandedPostAnchorDeposit`)

## 2. Modeled Safety & Inductive Invariants

1. **`VaultSolvency`**: Total Layer-1 DRC-20 vault token balance is always at least the sum of per-rollup locked custody across all sovereign rollups.
2. **`CrossRollupAssetIsolation`**: A malicious or misbehaving rollup can never draw down the locked DRC-20 custody of a sibling rollup sharing the same Layer-1 token contract (`rollupLocked[r] >= 0` and per-rollup debit bounds hold even without watchtower slashing).
3. **`L2SupplyConservation`**: Active circulating Layer-2 supply (`available + reserved`) never exceeds `MaxSupply`, while cumulative `totalMinted` supports multi-cycle turnover (`totalMinted = available + reserved + withdrawn`).
4. **`FinalizedEscapeSolvency`**: Unescaped finalized Layer-2 state leaves, unclaimed finalized withdrawals, and unescaped post-cutoff deposits are strictly disjoint and bounded by `rollupLocked[r]`.
5. **`CutoffAndEscapesConsistency`**: Finalized escape-state proofs, deposit cutoff heights, and post-cutoff deposit refund flags remain mutually consistent across checkpoints and freeze transitions.
6. **`TerminalFinalityAndNullifiers`**: Single-use withdrawal claim and escape nullifiers cannot be replayed once consumed, and terminal settlement statuses (`FINALIZED`, `SLASHED`) never revert.
7. **`NoStrandedPostAnchorDeposit`**: Enforcing strict `coveredL1Height < l1Height` prevents deposits executed later in the same anchor block from being stranded between the finalized state root and the post-cutoff deposit refund window.

## 3. Unbounded Inductive Proof (`Z3 v5.3.3`)

Finite-state TLC model checking covers bounded domains (`Rollups`, `Users`, `Deposits`, `MaxSupply`, `MaxHeight`). To eliminate finite-parameter scaling gaps, [`HummingbirdDrc20BridgeEscapeInductive.smt2`](HummingbirdDrc20BridgeEscapeInductive.smt2) proves `Init => IndInv` and `IndInv /\ T_i => IndInv'` across all 14 protocol transitions over unbounded `Int` amounts, heights, supply caps, and arbitrary entity sets (`52/52` SMT-LIB2 obligations: 19 `sat` non-vacuity witnesses, 19 `unsat` inductive proofs, 4 strengthening-clause ablations, 5 single-mutation negative controls, and 5 unmutated anti-sabotage controls).

## 4. Explicit Modeling Boundaries

- **Watchtower & Challenge-Window Assumption:** `FinalizedEscapeSolvency` assumes that an inflated pending settlement is challenged and slashed before the challenge window expires (`AssumeWatchtowerSlashesOverflow = TRUE`). Under `AssumeWatchtowerSlashesOverflow = FALSE`, `CrossRollupAssetIsolation` and `VaultSolvency` still hold unconditionally across sibling rollups.
- **Aggregate Accumulators in SMT-LIB2:** The unbounded Z3 proof encodes per-rollup totals via inductive aggregate accumulators (updated identically to per-element sums) rather than higher-order finite-set summation, while TLC verifies exact finite-set sums over concrete domains.
- **Freeze Trigger & Post-Freeze Liveness:** The model verifies safety of forced-exit request, delay-gated freeze, and unilateral escape claims; Layer-1 transaction inclusion liveness and honest sequencer fee economics are outside the safety proof boundary.
