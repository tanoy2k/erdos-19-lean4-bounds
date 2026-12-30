import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Finite Gram bounds for signed real vectors; no EFL-specific types or assumptions. -/

open scoped BigOperators

namespace Erdos19.GramCode

/-- Sum bounds with one distinguished entry and a uniform bound on the other entries. -/
theorem sum_le_of_diag_offdiag {ι : Type*} (I : Finset ι) (f : ι → ℝ)
    (i : ι) (hi : i ∈ I) (D T : ℝ) (hdiag : f i ≤ D)
    (hoff : ∀ j ∈ I, i ≠ j → f j ≤ T) :
    (∑ j ∈ I, f j) ≤ D + ((I.card : ℝ) - 1) * T := by
  classical
  calc
    (∑ j ∈ I, f j) ≤ ∑ j ∈ I, (T + if j = i then D - T else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases h : j = i
      · subst j
        simpa using hdiag
      · simpa [h] using hoff j hj (Ne.symm h)
    _ = D + ((I.card : ℝ) - 1) * T := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq', ite_eq_left hi]
      ring

/-- A row sum of the Gram matrix is bounded by the diagonal bound plus the other entries. -/
theorem gram_row_bound {ι α : Type*} (I : Finset ι) (X : Finset α) (r : ι → α → ℝ)
    (D T : ℝ) (i : ι) (hi : i ∈ I)
    (hnorm : (∑ x ∈ X, (r i x)^2) ≤ D)
    (hpair : ∀ j ∈ I, i ≠ j → (∑ x ∈ X, r i x * r j x) ≤ T) :
    (∑ j ∈ I, ∑ x ∈ X, r i x * r j x) ≤ D + ((I.card : ℝ) - 1) * T := by
  exact sum_le_of_diag_offdiag I (fun j => ∑ x ∈ X, r i x * r j x) i hi D T
    (by simpa only [pow_two] using hnorm) hpair

/-- Equal row sums and bounded Gram entries give a finite-dimensional size inequality. -/
theorem gram_code_bound {ι α : Type*} (I : Finset ι) (X : Finset α) (r : ι → α → ℝ)
    (d D T : ℝ) (hI : I.Nonempty)
    (hrow : ∀ i ∈ I, (∑ x ∈ X, r i x) = d)
    (hnorm : ∀ i ∈ I, (∑ x ∈ X, (r i x)^2) ≤ D)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (∑ x ∈ X, r i x * r j x) ≤ T) :
    (I.card : ℝ) * d^2 ≤ (X.card : ℝ) * (D + ((I.card : ℝ) - 1) * T) := by
  let s : α → ℝ := fun x => ∑ i ∈ I, r i x
  let B : ℝ := D + ((I.card : ℝ) - 1) * T
  have hs : (∑ x ∈ X, s x) = (I.card : ℝ) * d := by
    change (∑ x ∈ X, ∑ i ∈ I, r i x) = _
    rw [Finset.sum_comm]
    calc
      (∑ i ∈ I, ∑ x ∈ X, r i x) = ∑ _i ∈ I, d := Finset.sum_congr rfl hrow
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have he : (∑ x ∈ X, (s x)^2) ≤ (I.card : ℝ) * B := by
    calc
      (∑ x ∈ X, (s x)^2) = ∑ x ∈ X, ∑ i ∈ I, r i x * s x := by
        apply Finset.sum_congr rfl
        intro x _
        rw [pow_two]
        exact Finset.sum_mul I (fun i => r i x) (s x)
      _ = ∑ i ∈ I, ∑ x ∈ X, r i x * s x := Finset.sum_comm
      _ = ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ X, r i x * r j x := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          (∑ x ∈ X, r i x * s x) = ∑ x ∈ X, ∑ j ∈ I, r i x * r j x := by
            apply Finset.sum_congr rfl
            intro x _
            exact Finset.mul_sum I (fun j => r j x) (r i x)
          _ = _ := Finset.sum_comm
      _ ≤ ∑ _i ∈ I, B := Finset.sum_le_sum fun i hi =>
        gram_row_bound I X r D T i hi (hnorm i hi) (hpair i hi)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq X (fun _ => (1 : ℝ)) s
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  rw [hs] at hc
  have hN : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  change (I.card : ℝ) * d^2 ≤ (X.card : ℝ) * B
  refine le_of_mul_le_mul_of_pos_left ?_ hN
  calc
    (I.card : ℝ) * ((I.card : ℝ) * d^2) = ((I.card : ℝ) * d)^2 := by ring
    _ ≤ (X.card : ℝ) * ∑ x ∈ X, (s x)^2 := hc
    _ ≤ (X.card : ℝ) * ((I.card : ℝ) * B) :=
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg X.card)
    _ = (I.card : ℝ) * ((X.card : ℝ) * B) := by ring

end Erdos19.GramCode

#print axioms Erdos19.GramCode.sum_le_of_diag_offdiag
#print axioms Erdos19.GramCode.gram_row_bound
#print axioms Erdos19.GramCode.gram_code_bound
