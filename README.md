# Erdős Problem #19 (Erdős–Faber–Lovász Conjecture) — Standalone Lean 4.37.1 Partial Formalization (v1.0.0)

Self-contained Lean 4.37.1 formalization (7 modules, 33 verified theorems, standard axioms `{propext, Classical.choice, Quot.sound}` only) establishing verified partial structural bounds for **Erdős Problem #19 (Erdős–Faber–Lovász Conjecture)**.

> **Scope & Epistemic Honesty:** This release does **not** claim full settlement of Erdős Problem #19. All theorems are verified directly by the Lean 4.37.1 kernel with zero unproven placeholders and zero external axioms.

## Verified Modules

| Module | Theorems | Highlight |
| :--- | :---: | :--- |
| `Erdos19/LocalExposure.lean` | 7 | `local_exposure_surgery` |
| `Erdos19/CapacitatedSelector.lean` | 2 | `weighted_hall` |
| `Erdos19/ParityAllocation.lean` | 3 | `omission_count` |
| `Erdos19/WeightedParityObstruction.lean` | 14 | `width_eq_one_of_covered` |
| `Erdos19/ShiftedProductTransfer.lean` | 1 | `map_zero_probe` |
| `Erdos19/MarginalCapacity.lean` | 3 | `allocate` |
| `Erdos19/GramCode.lean` | 3 | `gram_code_bound` |

## Build

```bash
lake build
```
