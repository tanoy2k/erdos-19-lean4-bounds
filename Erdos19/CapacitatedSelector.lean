import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity

namespace Erdos19.Selector

/-- If each term contributes at least `d`, the sum pays for every index. -/
theorem constant_mul_card_le_sum {ι : Type*} (S : Finset ι) (w : ι → ℕ) (d : ℕ)
    (h : ∀ i ∈ S, d ≤ w i) : d * S.card ≤ ∑ i ∈ S, w i := by
  calc
    d * S.card = ∑ _i ∈ S, d := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ S, w i := Finset.sum_le_sum h

section Count
variable {V A B : Type*} [DecidableEq V] [DecidableEq A] [DecidableEq B]

/-- The actual candidate points in any collection of requested fibers pay for
its capacity-weighted neighborhood. No simplicity assumption on incidences. -/
theorem weighted_hall (U : Finset V) (D : Finset A) (P : V → A) (Q : V → B)
    (d : ℕ) (hd : 0 < d) (cap : B → ℕ)
    (hP : ∀ a ∈ D, d ≤ (U.filter (fun v => P v = a)).card)
    (hQ : ∀ b, (U.filter (fun v => Q v = b)).card ≤ d * cap b)
    (S : Finset ↥D) :
    S.card ≤ ∑ b ∈ (S.biUnion (fun a => U.filter (fun v => P v = a.val))).image Q, cap b := by
  let F (a : ↥D) := U.filter (fun v => P v = a.val)
  let W := S.biUnion F
  change S.card ≤ ∑ b ∈ W.image Q, cap b
  have hw : W ⊆ U := by
    intro v hv
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp ha).1
  have hf : (S : Set ↥D).PairwiseDisjoint F := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    exact hab (Subtype.ext ((Finset.mem_filter.mp hva).2.symm.trans (Finset.mem_filter.mp hvb).2))
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    d * S.card ≤ W.card := by
      rw [Finset.card_biUnion hf]
      exact constant_mul_card_le_sum S (fun a => (F a).card) d (fun a _ => hP a.val a.property)
    _ = ∑ b ∈ W.image Q, (W.filter (fun v => Q v = b)).card :=
      Finset.card_eq_sum_card_image Q W
    _ ≤ ∑ b ∈ W.image Q, d * cap b := by
      apply Finset.sum_le_sum
      intro b _
      refine le_trans (Finset.card_le_card ?_) (hQ b)
      intro v hv
      obtain ⟨hv', hq⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hw hv', hq⟩
    _ = d * ∑ b ∈ W.image Q, cap b := by rw [Finset.mul_sum]
end Count

#print axioms constant_mul_card_le_sum
#print axioms weighted_hall
end Erdos19.Selector
