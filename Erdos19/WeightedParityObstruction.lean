import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card

open scoped BigOperators

namespace Erdos19.WeightedParityObstruction

variable {α β : Type*}

/-- Incidence bound with a separate capacity at each column. -/
theorem weighted_incidence_variable (R : Finset α) (G : Finset β) (M : α → β → ℕ)
    (h : α → ℕ) (cap : β → ℕ) (row : ∀ i ∈ R, h i ≤ ∑ j ∈ G, M i j)
    (col : ∀ j ∈ G, (∑ i ∈ R, M i j) ≤ cap j) :
    (∑ i ∈ R, h i) ≤ ∑ j ∈ G, cap j := by
  calc
    _ ≤ ∑ i ∈ R, ∑ j ∈ G, M i j := Finset.sum_le_sum row
    _ = ∑ j ∈ G, ∑ i ∈ R, M i j := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum col

theorem weighted_incidence_bound (R : Finset α) (G : Finset β) (M : α → β → ℕ)
    (h : α → ℕ) (w : ℕ) (row : ∀ i ∈ R, h i ≤ ∑ j ∈ G, M i j)
    (col : ∀ j ∈ G, (∑ i ∈ R, M i j) ≤ w) : (∑ i ∈ R, h i) ≤ G.card * w := by
  simpa using weighted_incidence_variable R G M h (fun _ => w) row col

theorem weighted_threshold_false (R : Finset α) (G : Finset β) (M : α → β → ℕ)
    (h : α → ℕ) (w : ℕ) (row : ∀ i ∈ R, h i ≤ ∑ j ∈ G, M i j)
    (col : ∀ j ∈ G, (∑ i ∈ R, M i j) ≤ w)
    (over : G.card * w < ∑ i ∈ R, h i) : False :=
  (not_lt_of_ge (weighted_incidence_bound R G M h w row col)) over

theorem unit_column_sum (R : Finset α) (m : α → ℕ) (unit : ∀ i ∈ R, m i ≤ 1) :
    (∑ i ∈ R, m i) = (R.filter fun i => 0 < m i).card := by
  calc
    _ = ∑ i ∈ R, if 0 < m i then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hu := unit i hi
      split <;> omega
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- An inactive witness precludes every distinct contributor, even when the
column is saturated. No assumption about weights is made here. -/
theorem support_le_one_of_inactive (T : Finset α) (Active : α → Prop)
    (noII : ∀ i ∈ T, ∀ k ∈ T, ¬ Active i → ¬ Active k → i = k)
    (noIA : ∀ i ∈ T, ∀ k ∈ T, ¬ Active i → Active k → False)
    (witness : ∃ i ∈ T, ¬ Active i) : T.card ≤ 1 := by
  obtain ⟨i, hi, hI⟩ := witness
  have eqw : ∀ k ∈ T, k = i := by
    intro k hk
    by_cases hA : Active k
    · exact (noIA i hi k hk hI hA).elim
    · exact noII k hk i hi hA hI
  exact Finset.card_le_one.mpr (fun k hk l hl => (eqw k hk).trans (eqw l hl).symm)

theorem unsaturated_support_le_one (T : Finset α) (Active : α → Prop)
    (noII : ∀ i ∈ T, ∀ k ∈ T, ¬ Active i → ¬ Active k → i = k)
    (noIA : ∀ i ∈ T, ∀ k ∈ T, ¬ Active i → Active k → False)
    (noAA : ∀ i ∈ T, ∀ k ∈ T, Active i → Active k → i = k) : T.card ≤ 1 := by
  by_cases hex : ∃ i ∈ T, ¬ Active i
  · exact support_le_one_of_inactive T Active noII noIA hex
  · have allA : ∀ i ∈ T, Active i := by
      intro i hi
      by_contra hn
      exact hex ⟨i, hi, hn⟩
    exact Finset.card_le_one.mpr (fun i hi k hk => noAA i hi k hk (allA i hi) (allA k hk))

section Structural
variable [DecidableEq α]

/-- The full ambient row set, not the robust subset, pays for selected users. -/
theorem saturated_complement_capacity (U S T : Finset α) (u : ℕ)
    (sel : S ⊆ U) (sat : S.card = u) (support : T ⊆ U)
    (omit : ∀ i ∈ T, i ∉ S) : T.card ≤ U.card - u := by
  have hsub : T ⊆ U \ S := fun i hi => Finset.mem_sdiff.mpr ⟨support hi, omit i hi⟩
  calc
    _ ≤ (U \ S).card := Finset.card_le_card hsub
    _ = _ := by rw [Finset.card_sdiff_of_subset sel, sat]

/-- Structural inputs, not consequences of minimality: unit incidence, an
ambient selection relation, and the three forbidden pair hypotheses. -/
structure ColumnRules (U R : Finset α) (G : Finset β) (M : α → β → ℕ)
    (Active : α → β → Prop) (Sat : β → Prop) (S : β → Finset α) (u : ℕ) : Prop where
  robust_sub : R ⊆ U
  unit : ∀ j ∈ G, ∀ i ∈ R, M i j ≤ 1
  selected_sub : ∀ j ∈ G, S j ⊆ U
  selected_card : ∀ j ∈ G, Sat j → (S j).card = u
  contributor_omits : ∀ j ∈ G, Sat j → ∀ i ∈ R, 0 < M i j → i ∉ S j
  no_two_inactive : ∀ j ∈ G, ∀ i ∈ R, ∀ k ∈ R,
    0 < M i j → 0 < M k j → ¬ Active i j → ¬ Active k j → i = k
  no_mixed : ∀ j ∈ G, ∀ i ∈ R, ∀ k ∈ R,
    0 < M i j → 0 < M k j → ¬ Active i j → Active k j → False
  unsat_no_two_active : ∀ j ∈ G, ¬ Sat j → ∀ i ∈ R, ∀ k ∈ R,
    0 < M i j → 0 < M k j → Active i j → Active k j → i = k

variable {U R : Finset α} {G : Finset β} {M : α → β → ℕ}
  {Active : α → β → Prop} {Sat : β → Prop} {S : β → Finset α} {u : ℕ}

theorem column_support_bound [DecidablePred Sat]
    (rules : ColumnRules U R G M Active Sat S u) {j : β} (hj : j ∈ G) :
    (R.filter fun i => 0 < M i j).card ≤ if Sat j then U.card - u else 1 := by
  let T := R.filter fun i => 0 < M i j
  have memT : ∀ {i}, i ∈ T → i ∈ R ∧ 0 < M i j := fun hi => Finset.mem_filter.mp hi
  change T.card ≤ _
  by_cases hs : Sat j
  · rw [if_pos hs]
    exact saturated_complement_capacity U (S j) T u (rules.selected_sub j hj)
      (rules.selected_card j hj hs) (fun _ hi => rules.robust_sub (memT hi).1)
      (fun i hi => rules.contributor_omits j hj hs i (memT hi).1 (memT hi).2)
  · rw [if_neg hs]
    apply unsaturated_support_le_one T (fun i => Active i j)
    · exact fun i hi k hk => rules.no_two_inactive j hj i (memT hi).1 k (memT hk).1
        (memT hi).2 (memT hk).2
    · exact fun i hi k hk => rules.no_mixed j hj i (memT hi).1 k (memT hk).1
        (memT hi).2 (memT hk).2
    · exact fun i hi k hk => rules.unsat_no_two_active j hj hs i (memT hi).1 k (memT hk).1
        (memT hi).2 (memT hk).2

/-- Nonuniform obstruction: a saturated column pays only for the unselected
ambient rows. In particular its capacity is zero when `u = U.card`. -/
theorem structural_nonuniform_bound [DecidablePred Sat]
    (rules : ColumnRules U R G M Active Sat S u) (h : α → ℕ)
    (row : ∀ i ∈ R, h i ≤ ∑ j ∈ G, M i j) :
    (∑ i ∈ R, h i) ≤ ∑ j ∈ G, if Sat j then U.card - u else 1 := by
  apply weighted_incidence_variable R G M h _ row
  intro j hj
  rw [unit_column_sum R (fun i => M i j) (rules.unit j hj)]
  exact column_support_bound rules hj

theorem structural_uniform_bound (rules : ColumnRules U R G M Active Sat S u) (h : α → ℕ)
    (row : ∀ i ∈ R, h i ≤ ∑ j ∈ G, M i j) :
    (∑ i ∈ R, h i) ≤ G.card * max 1 (U.card - u) := by
  classical
  calc
    _ ≤ ∑ j ∈ G, if Sat j then U.card - u else 1 := structural_nonuniform_bound rules h row
    _ ≤ ∑ _j ∈ G, max 1 (U.card - u) := by
      apply Finset.sum_le_sum
      intro j _
      split
      · exact le_max_right _ _
      · exact le_max_left _ _
    _ = _ := by simp

/-- Only robust rows outside the exceptional set must meet the row lower bound. -/
theorem exceptional_rows_false (E : Finset α)
    (rules : ColumnRules U (U \ E) G M Active Sat S u) (h : α → ℕ)
    (row : ∀ i ∈ U \ E, h i ≤ ∑ j ∈ G, M i j)
    (over : G.card * max 1 (U.card - u) < ∑ i ∈ U \ E, h i) : False :=
  (not_lt_of_ge (structural_uniform_bound rules h row)) over

theorem exceptional_rows_constant_false (E : Finset α) (hE : E ⊆ U)
    (rules : ColumnRules U (U \ E) G M Active Sat S u) (d : ℕ)
    (row : ∀ i ∈ U \ E, d ≤ ∑ j ∈ G, M i j)
    (over : G.card * max 1 (U.card - u) < d * (U.card - E.card)) : False := by
  apply exceptional_rows_false E rules (fun _ => d) row
  simpa [Finset.card_sdiff_of_subset hE, Nat.mul_comm] using over

end Structural

theorem width_eq_one_of_small {v u : ℕ} (hv : v < 2) : max 1 (v - u) = 1 := by
  omega

theorem width_eq_one_of_covered {v u : ℕ} (hv : v ≤ u) : max 1 (v - u) = 1 := by
  simp [Nat.sub_eq_zero_of_le hv]

#print axioms weighted_incidence_variable
#print axioms weighted_incidence_bound
#print axioms weighted_threshold_false
#print axioms unit_column_sum
#print axioms support_le_one_of_inactive
#print axioms unsaturated_support_le_one
#print axioms saturated_complement_capacity
#print axioms ColumnRules
#print axioms column_support_bound
#print axioms structural_nonuniform_bound
#print axioms structural_uniform_bound
#print axioms exceptional_rows_false
#print axioms exceptional_rows_constant_false
#print axioms width_eq_one_of_small
#print axioms width_eq_one_of_covered

end Erdos19.WeightedParityObstruction
