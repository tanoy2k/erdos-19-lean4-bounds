import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace MarginalCapacity19

theorem blocked_bin_charge {R C P d h u q : ℕ}
    (hR : 0 < R) (hcap : R * P < (R * C + 1) * d)
    (hhd : h ≤ d) (hb : q = C ∨ P < u + q * h) :
    R * P < R * (u + q * d) + d := by
  rcases hb with rfl | hb
  · have hle := Nat.mul_le_mul_left R (Nat.le_add_left (q * d) u)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hcap
    omega
  · have hle := Nat.mul_le_mul_left q hhd
    have hs : P < u + q * d := by omega
    have hmul := Nat.mul_lt_mul_of_pos_left hs hR
    omega

theorem next_slot {ι : Type*} (S : Finset ι) (u q : ι → ℕ)
    {R C P d h : ℕ} (hne : S.Nonempty) (hm : S.card ≤ R)
    (hcap : R * P < (R * C + 1) * d) (hhd : h ≤ d)
    (hq : ∀ i ∈ S, q i ≤ C)
    (ht : (∑ i ∈ S, u i) + ((∑ i ∈ S, q i) + 1) * d ≤ S.card * P) :
    ∃ i ∈ S, q i < C ∧ u i + q i * h ≤ P := by
  by_contra hn
  have hcpos := Finset.card_pos.mpr hne
  have hR : 0 < R := by omega
  have charges : ∀ i ∈ S, R * P < R * (u i + q i * d) + d := by
    intro i hi
    apply blocked_bin_charge hR hcap hhd
    have hqi := hq i hi
    have hn' : ¬ (q i < C ∧ u i + q i * h ≤ P) := fun hh => hn ⟨i, hi, hh⟩
    omega
  have hs := Finset.sum_lt_sum_of_nonempty hne charges
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul] at hs
  have ht' := Nat.mul_le_mul_left R ht
  have hm' := Nat.mul_le_mul_right d hm
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add] at ht'
  simp only [Nat.mul_assoc] at ht'
  simp only [Nat.mul_add] at hs
  change R * (S.card * P) < R * (∑ i ∈ S, u i) +
    R * ((∑ i ∈ S, q i) * d) + S.card * d at hs
  omega

theorem allocate {ι : Type*} (S : Finset ι) (u : ι → ℕ)
    {R C P d h : ℕ} (hne : S.Nonempty) (hm : S.card ≤ R)
    (hcap : R * P < (R * C + 1) * d) (hhd : h ≤ d)
    (l : ℕ) (ht : (∑ i ∈ S, u i) + l * d ≤ S.card * P) :
    ∃ q : ι → ℕ, (∑ i ∈ S, q i) = l ∧ (∀ i ∈ S, q i ≤ C) ∧
      (∀ i ∈ S, q i = 0 ∨ u i + (q i - 1) * h ≤ P) := by
  classical
  induction l with
  | zero => exact ⟨fun _ => 0, by simp, fun _ _ => Nat.zero_le _, fun _ _ => Or.inl rfl⟩
  | succ l ih =>
    have hprev : l * d ≤ (l + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ l)
    obtain ⟨q, he, hq, hfit⟩ := ih (by omega)
    obtain ⟨i, hi, hqi, hui⟩ := next_slot S u q hne hm hcap hhd hq (by simpa only [he] using ht)
    refine ⟨fun j => q j + if j = i then 1 else 0, ?_, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, he]
      simp [hi]
    · intro j hj
      by_cases hji : j = i
      · subst j
        simpa using Nat.succ_le_of_lt hqi
      · simpa [hji] using hq j hj
    · intro j hj
      by_cases hji : j = i
      · subst j
        exact Or.inr (by simpa using hui)
      · simpa [hji] using hfit j hj

end MarginalCapacity19

#check MarginalCapacity19.blocked_bin_charge
#check MarginalCapacity19.next_slot
#check MarginalCapacity19.allocate
#print axioms MarginalCapacity19.blocked_bin_charge
#print axioms MarginalCapacity19.next_slot
#print axioms MarginalCapacity19.allocate
