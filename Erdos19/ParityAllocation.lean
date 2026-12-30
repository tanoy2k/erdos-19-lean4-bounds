import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card

open scoped BigOperators

namespace Erdos19.ParityAllocation

variable {ρ κ : Type*} [DecidableEq ρ] [DecidableEq κ]

/-- Count incidences in either order, restricting each row to the ambient columns. -/
theorem incidence_balance (S : Finset ρ) (G : Finset κ) (O : ρ → Finset κ)
    (hsub : ∀ i ∈ S, O i ⊆ G) :
    (∑ i ∈ S, (O i).card) = ∑ c ∈ G, (S.filter fun i => c ∈ O i).card := by
  calc
    (∑ i ∈ S, (O i).card) = ∑ i ∈ S, ∑ c ∈ G, if c ∈ O i then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      have he : G.filter (fun c => c ∈ O i) = O i := by
        ext c
        exact Finset.mem_filter.trans ⟨And.right, fun hc => ⟨hsub i hi hc, hc⟩⟩
      simp [he]
    _ = ∑ c ∈ G, ∑ i ∈ S, if c ∈ O i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ c ∈ G, (S.filter fun i => c ∈ O i).card := by
      apply Finset.sum_congr rfl
      intro c _
      rw [← Finset.sum_filter]
      simp

/-- Rectangular incidence bound: row lower bounds and column upper bounds may differ. -/
theorem incidence_bound (S : Finset ρ) (G : Finset κ) (O : ρ → Finset κ) (d k : ℕ)
    (hsub : ∀ i ∈ S, O i ⊆ G) (hrow : ∀ i ∈ S, d ≤ (O i).card)
    (hcol : ∀ c ∈ G, (S.filter fun i => c ∈ O i).card ≤ k) : S.card * d ≤ G.card * k := by
  calc
    S.card * d = ∑ _i ∈ S, d := by simp
    _ ≤ ∑ i ∈ S, (O i).card := Finset.sum_le_sum hrow
    _ = ∑ c ∈ G, (S.filter fun i => c ∈ O i).card := incidence_balance S G O hsub
    _ ≤ ∑ _c ∈ G, k := Finset.sum_le_sum hcol
    _ = G.card * k := by simp

/-- When the row lower bound equals the positive column capacity, there are at
least as many columns as rows. -/
theorem omission_count (S : Finset ρ) (G : Finset κ) (O : ρ → Finset κ) (h : ℕ)
    (hh : 0 < h) (hsub : ∀ i ∈ S, O i ⊆ G) (hrow : ∀ i ∈ S, h ≤ (O i).card)
    (hcol : ∀ c ∈ G, (S.filter fun i => c ∈ O i).card ≤ h) : S.card ≤ G.card := by
  exact Nat.le_of_mul_le_mul_right (incidence_bound S G O h h hsub hrow hcol) hh

#print axioms incidence_balance
#print axioms incidence_bound
#print axioms omission_count

end Erdos19.ParityAllocation
