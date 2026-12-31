# Dynamis Formal Specifications

Formal TLA+ protocol specifications for **Peregrine** Layer-1 BFT finality and **Hummingbird** sovereign Layer-2 rollups.

All active specifications under `peregrine/` and `hummingbird/` are continuously model-checked in CI with immutable official **TLC `v1.7.4`** (`tla2tools.jar`, SHA-256 `936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88`), including **adversarial mutant configurations** proving each safety invariant fails closed when a required protocol guard is weakened or omitted.

---

## Active Protocol Specifications

### Layer-1 Consensus (`peregrine/`)

| Specification | Safe Configs | Adversarial Mutants | Verified Properties |
| :--- | :--- | :--- | :--- |
| `peregrine/PeregrineBftSafety.tla` | `PeregrineBftSafety.cfg`, `PeregrineBftEpochReconfig.cfg` | `PeregrineBftSafetyMutant.cfg`, `PeregrineBftEpochReconfigSkipBoundaryMutant.cfg`, `PeregrineBftEpochReconfigDropLockMutant.cfg`, `PeregrineBftEpochReconfigChurnMutant.cfg` | Two-phase Prepare/Commit QC agreement, durable vote locking across crash-restart, epoch-boundary `CommitQC(V_0)` activation gate (`V_0 -> V_1`), continuing-validator lock retention, and `<= 1/3` churn bound |

### Layer-2 Sovereign Rollups (`hummingbird/`)

| Specification | Configs (Safe / Liveness / Inductive) | Adversarial Mutants | Verified Properties |
| :--- | :--- | :--- | :--- |
| `hummingbird/HummingbirdWithdrawalsAndBonds.tla` | `HummingbirdWithdrawalsAndBonds.cfg` | `HummingbirdWithdrawalsAndBondsMutant.cfg`, `HummingbirdWithdrawalsAndBondsBondMutant.cfg`, `HummingbirdWithdrawalsAndBondsFenceMutant.cfg` | Bridge supply conservation, lease-fenced withdrawal safety, challenge-window enforcement, odd-safe bond slashing, and secondary challenger release |
| `hummingbird/HummingbirdDurableAdmission.tla` | `HummingbirdDurableAdmission.cfg`, `HummingbirdDurableAdmissionLiveness.cfg` | `HummingbirdDurableAdmissionMutant.cfg` | Lease fencing, atomic FIFO admission, and nonce continuity |
| `hummingbird/HummingbirdBlockInclusion.tla` | `HummingbirdBlockInclusionInitiation.cfg`, `HummingbirdBlockInclusionConsecution.cfg`, `HummingbirdBlockInclusionReachable.cfg`, `HummingbirdBlockInclusionLiveness.cfg` | `HummingbirdBlockInclusionMutant.cfg` | Canonical head extension, FIFO inclusion, heartbeat exclusion, and failover continuity |
| `hummingbird/HummingbirdTransferEligibility.tla` | `HummingbirdTransferEligibilityInitiation.cfg`, `HummingbirdTransferEligibilityConsecution.cfg`, `HummingbirdTransferEligibilityReachable.cfg` | `HummingbirdTransferEligibilityMutant.cfg` | Deposit conservation, balance reservation invariants, and balance-guard fail-closed mutant |
| `hummingbird/HummingbirdTransferExecution.tla` | `HummingbirdTransferExecutionInitiation.cfg`, `HummingbirdTransferExecutionConsecution.cfg`, `HummingbirdTransferExecutionReachable.cfg` | `HummingbirdTransferExecutionMutant.cfg` | FIFO transfer execution, fee escrow, integer accounting conservation, and at-most-once state mutation |
| `hummingbird/HummingbirdOptimisticSettlement.tla` | `HummingbirdOptimisticSettlementInitiation.cfg`, `HummingbirdOptimisticSettlementConsecution.cfg`, `HummingbirdOptimisticSettlementReachable.cfg`, `HummingbirdOptimisticSettlementLiveness.cfg` | `HummingbirdOptimisticSettlementMutant.cfg` | Canonical state-root inclusion, challenge deadline enforcement, fenced fee release, and bridge accounting |

---

## Reproduce Verification Locally with TLC `v1.7.4`

Requires Java 21 or Java 25:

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

# 5. Verify Hummingbird withdrawals and bonds (must exit 0)
java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC \
  -workers auto -cleanup \
  -config hummingbird/HummingbirdWithdrawalsAndBonds.cfg \
  hummingbird/HummingbirdWithdrawalsAndBonds.tla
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
