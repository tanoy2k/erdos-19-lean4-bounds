# AUDIT_BRIDGE — Erdős Problem #19 (Erdős–Faber–Lovász Conjecture) (v1.0.0)

## 1. Scope & Non-Overclaim Statement
- Self-contained Lean 4.37.1 partial formalization (7 independent modules, 33 theorems) for Erdős Problem #19.
- Full conjecture is **not** claimed.

## 2. Module Mapping

| Module | Theorem Count | Key Verified Theorem |
| :--- | :---: | :--- |
| `Erdos19/LocalExposure.lean` | 7 | `local_exposure_surgery` |
| `Erdos19/CapacitatedSelector.lean` | 2 | `weighted_hall` |
| `Erdos19/ParityAllocation.lean` | 3 | `omission_count` |
| `Erdos19/WeightedParityObstruction.lean` | 14 | `width_eq_one_of_covered` |
| `Erdos19/ShiftedProductTransfer.lean` | 1 | `map_zero_probe` |
| `Erdos19/MarginalCapacity.lean` | 3 | `allocate` |
| `Erdos19/GramCode.lean` | 3 | `gram_code_bound` |

## 3. External Theorems Ledger
Zero external theorems used — 100% elementary Mathlib4 / Lean 4.37.1 kernel proofs.
