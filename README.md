# Dynamis Formal Specifications

Formal TLA+ protocol specifications and unbounded SMT-LIB2 inductive proofs for **Peregrine** Layer-1 BFT finality and **Hummingbird** sovereign Layer-2 rollups.

All active TLA+ specifications under `peregrine/` and `hummingbird/` are continuously model-checked in CI with immutable official **TLC `v1.7.4`** (`tla2tools.jar`, SHA-256 `936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88`), and unbounded bridge inductive proofs are checked with **Z3 `v5.3.3`**, including **adversarial mutant and ablation configurations** proving each safety invariant fails closed when a required protocol guard is weakened or omitted.

---

## Active Protocol Specifications

### Layer-1 Consensus (`peregrine/`)

| Specification | Safe Configs | Adversarial Mutants | Verified Properties |
| :--- | :--- | :--- | :--- |
| `peregrine/PeregrineBftSafety.tla` | `PeregrineBftSafety.cfg`, `PeregrineBftEpochReconfig.cfg` | `PeregrineBftSafetyMutant.cfg`, `PeregrineBftEpochReconfigSkipBoundaryMutant.cfg`, `PeregrineBftEpochReconfigDropLockMutant.cfg`, `PeregrineBftEpochReconfigChurnMutant.cfg` | Two-phase Prepare/Commit QC agreement, durable vote locking across crash-restart, epoch-boundary `CommitQC(V_0)` activation gate (`V_0 -> V_1`), continuing-validator lock retention, and `<= 1/3` churn bound |

### Layer-2 Sovereign Rollups (`hummingbird/`)

| Specification | Configs / Proofs (Safe / Liveness / Inductive) | Adversarial Mutants / Ablations | Verified Properties |
| :--- | :--- | :--- | :--- |
| `hummingbird/HummingbirdDrc20BridgeEscape.tla` + [`HummingbirdDrc20BridgeEscapeInductive.smt2`](hummingbird/HummingbirdDrc20BridgeEscapeInductive.smt2) ([model notes](hummingbird/HUMMINGBIRD_DRC20_BRIDGE_ESCAPE_MODEL.md)) | `HummingbirdDrc20BridgeEscapeInitiation.cfg`, `HummingbirdDrc20BridgeEscapeConsecution.cfg`, `HummingbirdDrc20BridgeEscapeConsecutionTwoUser.cfg`, `HummingbirdDrc20BridgeEscape.cfg`, `HummingbirdDrc20BridgeEscapeCoexistence.cfg`, `HummingbirdDrc20BridgeEscapeByzantineIsolation.cfg`, plus `52/52` unbounded Z3 `v5.3.3` SMT-LIB2 obligations | `HummingbirdDrc20BridgeEscapeSafetyOnlyAblation.cfg`, `HummingbirdDrc20BridgeEscapeC1OverlapMutant.cfg`, `HummingbirdDrc20BridgeEscapeCutoffMutant.cfg`, `HummingbirdDrc20BridgeEscapeCrossRollupMutant.cfg`, `HummingbirdDrc20BridgeEscapeFeeOnTransferMutant.cfg`, `HummingbirdDrc20BridgeEscapeSameHeightMutant.cfg` | L1 DRC-20 vault solvency, Byzantine cross-rollup escrow isolation, L2 multi-asset supply cycling conservation, disjoint finalized escape solvency, post-cutoff deposit refunds, single-use nullifiers, and no same-height deposit stranding |
| `hummingbird/HummingbirdWithdrawalsAndBonds.tla` | `HummingbirdWithdrawalsAndBonds.cfg` | `HummingbirdWithdrawalsAndBondsMutant.cfg`, `HummingbirdWithdrawalsAndBondsBondMutant.cfg`, `HummingbirdWithdrawalsAndBondsFenceMutant.cfg` | Bridge supply conservation, lease-fenced withdrawal safety, challenge-window enforcement, odd-safe bond slashing, and secondary challenger release |
| `hummingbird/HummingbirdDurableAdmission.tla` | `HummingbirdDurableAdmission.cfg`, `HummingbirdDurableAdmissionLiveness.cfg` | `HummingbirdDurableAdmissionMutant.cfg` | Lease fencing, atomic FIFO admission, and nonce continuity |
| `hummingbird/HummingbirdBlockInclusion.tla` | `HummingbirdBlockInclusionInitiation.cfg`, `HummingbirdBlockInclusionConsecution.cfg`, `HummingbirdBlockInclusionReachable.cfg`, `HummingbirdBlockInclusionLiveness.cfg` | `HummingbirdBlockInclusionMutant.cfg` | Canonical head extension, FIFO inclusion, heartbeat exclusion, and failover continuity |
| `hummingbird/HummingbirdTransferEligibility.tla` | `HummingbirdTransferEligibilityInitiation.cfg`, `HummingbirdTransferEligibilityConsecution.cfg`, `HummingbirdTransferEligibilityReachable.cfg` | `HummingbirdTransferEligibilityMutant.cfg` | Deposit conservation, balance reservation invariants, and balance-guard fail-closed mutant |
| `hummingbird/HummingbirdTransferExecution.tla` | `HummingbirdTransferExecutionInitiation.cfg`, `HummingbirdTransferExecutionConsecution.cfg`, `HummingbirdTransferExecutionReachable.cfg` | `HummingbirdTransferExecutionMutant.cfg` | FIFO transfer execution, fee escrow, integer accounting conservation, and at-most-once state mutation |
| `hummingbird/HummingbirdOptimisticSettlement.tla` | `HummingbirdOptimisticSettlementInitiation.cfg`, `HummingbirdOptimisticSettlementConsecution.cfg`, `HummingbirdOptimisticSettlementReachable.cfg`, `HummingbirdOptimisticSettlementLiveness.cfg` | `HummingbirdOptimisticSettlementMutant.cfg` | Canonical state-root inclusion, challenge deadline enforcement, fenced fee release, and bridge accounting |

---

## Reproduce Verification Locally with TLC `v1.7.4` & Z3 `v5.3.3`

Requires Java 21 or Java 25 (and Z3 `v5.3.3` for the unbounded SMT-LIB2 proof):

```bash
# 1. Download and verify immutable official TLA+ Tools v1.7.4
curl -fL https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar -o tla2tools.jar
echo "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88  tla2tools.jar" | shasum -a 256 -c -

# 2. Verify Peregrine BFT safety (must exit 0 with zero invariant violations)
java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC \
  -workers auto -cleanup \
  -config peregrine/PeregrineBftSafety.cfg \
  peregrine/PeregrineBftSafety.tla

# 3. Verify Peregrine epoch reconfiguration V_0 -> V_1 (must exit 0)
java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC \
  -workers auto -cleanup \
  -config peregrine/PeregrineBftEpochReconfig.cfg \
  peregrine/PeregrineBftSafety.tla

# 4. Run negative-control mutant (must FAIL with an invariant violation, exit != 0)
java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC \
  -workers auto -cleanup \
  -config peregrine/PeregrineBftSafetyMutant.cfg \
  peregrine/PeregrineBftSafety.tla

# 5. Verify Hummingbird DRC-20 bridge & escape hatch (safe BFS + consecution + negative mutant)
java -XX:+UseParallelGC -Xmx3g -cp tla2tools.jar tlc2.TLC \
  -workers 2 -cleanup \
  -config hummingbird/HummingbirdDrc20BridgeEscape.cfg \
  hummingbird/HummingbirdDrc20BridgeEscape.tla

java -XX:+UseParallelGC -Xmx3g -cp tla2tools.jar tlc2.TLC \
  -workers 2 -cleanup \
  -config hummingbird/HummingbirdDrc20BridgeEscapeConsecution.cfg \
  hummingbird/HummingbirdDrc20BridgeEscape.tla

# Expected to FAIL at State 2 violating FinalizedEscapeSolvency (exit != 0)
java -XX:+UseParallelGC -Xmx3g -cp tla2tools.jar tlc2.TLC \
  -workers 2 -cleanup \
  -config hummingbird/HummingbirdDrc20BridgeEscapeC1OverlapMutant.cfg \
  hummingbird/HummingbirdDrc20BridgeEscape.tla

# 6. Verify unbounded Z3 v5.3.3 inductive proof (52 obligations, ~1s)
z3 hummingbird/HummingbirdDrc20BridgeEscapeInductive.smt2
```

---

## Historical Archive (`archive-2026-02/`)

Earlier exploratory TLA+ specifications from February 2026 are preserved under [`archive-2026-02/`](archive-2026-02/README.md) for historical transparency. Those archived models predate the active Peregrine and Hummingbird settlement protocol and are not representative of the live public testnet.

---

## Related Links

- Public Documentation & Issue Tracker: [DynamisNetwork/dynamis-docs](https://github.com/DynamisNetwork/dynamis-docs)
- Research Papers: [DynamisNetwork/dynamis-papers](https://github.com/DynamisNetwork/dynamis-papers)
- Website: [https://dynamisnetwork.com](https://dynamisnetwork.com)

Copyright 2026 Dynamis Network. Built by Cryptozoa.
