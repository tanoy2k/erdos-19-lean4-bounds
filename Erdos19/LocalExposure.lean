import Mathlib.Algebra.Group.Basic

/-! Reserve-color surgery for two families of incident lines. -/
namespace Erdos19.Surgery

/-- Two different lines through the same point must have different colors. -/
def Proper {L V C : Type*} (I : L → V → Prop) (c : L → C) : Prop :=
  ∀ ⦃a b x⦄, a ≠ b → I a x → I b x → c a ≠ c b

/-- An ordinary line conflicts when it shares a point and a color with a heavy line. -/
def Conflict {V H P C : Type*} (IH : H → V → Prop) (IP : P → V → Prop)
    (base : P → C) (heavy : H → C) (p : P) : Prop :=
  ∃ h x, IP p x ∧ IH h x ∧ base p = heavy h

/-- Keep the base color except on conflicting lines, which get the reserve. -/
noncomputable def repaired {V H P C : Type*} (IH : H → V → Prop)
    (IP : P → V → Prop) (base : P → C) (heavy : H → C) (r : C) (p : P) : C :=
  open scoped Classical in
  if Conflict IH IP base heavy p then r else base p

section Generic
variable {V H P C : Type*} {IH : H → V → Prop} {IP : P → V → Prop}
variable {base : P → C} {heavy : H → C} {r : C}

lemma heavy_ne_repaired (hr : ∀ h, heavy h ≠ r) {h : H} {p : P} {x : V}
    (hh : IH h x) (hp : IP p x) : heavy h ≠ repaired IH IP base heavy r p := by
  classical
  by_cases hc : Conflict IH IP base heavy p
  · simpa only [repaired, ite_eq_left hc] using hr h
  · intro he
    rw [repaired, ite_eq_right hc] at he
    exact hc ⟨h, x, hp, hh, he.symm⟩

/-- No cross-family properness is assumed. The conflicting ordinary lines must be disjoint. -/
theorem reserve_color_surgery (hH : Proper IH heavy) (hP : Proper IP base)
    (hHr : ∀ h, heavy h ≠ r) (hPr : ∀ p, base p ≠ r)
    (hm : ∀ ⦃p q x⦄, p ≠ q → IP p x → IP q x →
      Conflict IH IP base heavy p → Conflict IH IP base heavy q → False) :
    Proper (Sum.elim IH IP) (Sum.elim heavy (repaired IH IP base heavy r)) := by
  intro a b x hab ha hb
  cases a with
  | inl h =>
    cases b with
    | inl k => exact hH (fun e => hab (congrArg Sum.inl e)) ha hb
    | inr p => exact heavy_ne_repaired hHr ha hb
  | inr p =>
    cases b with
    | inl h =>
      change repaired IH IP base heavy r p ≠ heavy h
      exact (heavy_ne_repaired (IP := IP) (base := base) hHr hb ha).symm
    | inr q =>
      change repaired IH IP base heavy r p ≠ repaired IH IP base heavy r q
      have hpq : p ≠ q := fun e => hab (congrArg Sum.inr e)
      classical
      by_cases hp : Conflict IH IP base heavy p <;>
        by_cases hq : Conflict IH IP base heavy q
      · exact (hm hpq ha hb hp hq).elim
      · simpa only [repaired, ite_eq_left hp, ite_eq_right hq] using (hPr q).symm
      · simpa only [repaired, ite_eq_right hp, ite_eq_left hq] using hPr p
      · simpa only [repaired, ite_eq_right hp, ite_eq_right hq] using hP hpq ha hb

end Generic
end Erdos19.Surgery

#print axioms Erdos19.Surgery.Proper
#print axioms Erdos19.Surgery.Conflict
#print axioms Erdos19.Surgery.repaired
#print axioms Erdos19.Surgery.heavy_ne_repaired
#print axioms Erdos19.Surgery.reserve_color_surgery

/-! The prefix is the unchanged iteration-9 generic snapshot. -/
namespace Erdos19.LocalExposure
open Erdos19.Surgery

variable {P H E C : Type*}

/-- Incidence in an ordered presentation of an unordered pair. -/
def Pair (x y z : P) : Prop := z = x ∨ z = y

/-- Incidence on an ordinary edge. -/
def Ends (a b : E → P) (e : E) : P → Prop := Pair (a e) (b e)

/-- An ordered occurrence of a chosen-color pair leaving a heavy line. -/
def Ex (B : H → P → Prop) (f : P → P → C) (k : H → C) (h : H) (x y : P) : Prop :=
  B h x ∧ ¬ B h y ∧ f x y = k h

section
variable {B : H → P → Prop} {f : P → P → C} {k : H → C} {a b : E → P}

/-- Orient an edge from any incident point, keeping its factor color. -/
theorem orient_edge (sym : ∀ ⦃x y⦄, x ≠ y → f x y = f y x)
    (distinct : ∀ e, a e ≠ b e) {e : E} {x : P} (hx : Ends a b e x) :
    ∃ y, x ≠ y ∧ (∀ z, Ends a b e z ↔ Pair x y z) ∧ f x y = f (a e) (b e) := by
  rcases hx with rfl | rfl
  · exact ⟨b e, distinct e, fun _ => Iff.rfl, rfl⟩
  · refine ⟨a e, (distinct e).symm, ?_, sym (distinct e).symm⟩
    intro z
    exact or_comm

/-- Uniqueness of the partner at each point gives properness on unordered edges. -/
theorem ordinary_proper (sym : ∀ ⦃x y⦄, x ≠ y → f x y = f y x)
    (inj : ∀ ⦃x y z⦄, x ≠ y → x ≠ z → f x y = f x z → y = z)
    (distinct : ∀ e, a e ≠ b e)
    (unique : ∀ ⦃e d⦄, (∀ z, Ends a b e z ↔ Ends a b d z) → e = d) :
    Proper (Ends a b) (fun e => f (a e) (b e)) := by
  intro e d x hed hxe hxd hc
  obtain ⟨y, hy, he, hcy⟩ := orient_edge sym distinct hxe
  obtain ⟨z, hz, hd, hcz⟩ := orient_edge sym distinct hxd
  have hyz : y = z := inj hy hz (hcy.trans (hc.trans hcz.symm))
  subst z
  exact hed (unique (fun t => (he t).trans (hd t).symm))

/-- Heavy properness needs partner existence but not partner injectivity. In the
one-exposure case, only a heavy line of the same chosen color is forbidden. -/
theorem heavy_proper
    (partner : ∀ h x, B h x → ∃ y, x ≠ y ∧ f x y = k h)
    (linear : ∀ ⦃h g x y⦄, h ≠ g → B h x → B g x → B h y → B g y → x = y)
    (free : ∀ ⦃h g x y⦄, Ex B f k h x y → k g = k h → B g x → B g y → False)
    (sep : ∀ ⦃h g x y u v z⦄, h ≠ g → Ex B f k h x y → Ex B f k g u v →
      Pair x y z → Pair u v z → False) : Proper B k := by
  intro h g x hhg hhx hgx hc
  obtain ⟨y, hxy, hf⟩ := partner h x hhx
  have hgcol : f x y = k g := hf.trans hc
  classical
  by_cases hhy : B h y <;> by_cases hgy : B g y
  · exact hxy (linear hhg hhx hgx hhy hgy)
  · exact free ⟨hgx, hgy, hgcol⟩ hc hhx hhy
  · exact free ⟨hhx, hhy, hf⟩ hc.symm hgx hgy
  · exact sep hhg ⟨hhx, hhy, hf⟩ ⟨hgx, hgy, hgcol⟩
      (Or.inl rfl : Pair x y x) (Or.inl rfl : Pair x y x)

/-- An ordinary conflict orients to an exposure with exactly the same endpoints. -/
theorem conflict_exposed (sym : ∀ ⦃x y⦄, x ≠ y → f x y = f y x)
    (distinct : ∀ e, a e ≠ b e)
    (outside : ∀ h e, ¬ (B h (a e) ∧ B h (b e)))
    {h : H} {e : E} {x : P} (hx : Ends a b e x) (hh : B h x)
    (hc : f (a e) (b e) = k h) :
    ∃ y, Ex B f k h x y ∧ ∀ z, Ends a b e z ↔ Pair x y z := by
  obtain ⟨y, _, he, hf⟩ := orient_edge sym distinct hx
  refine ⟨y, ⟨hh, ?_, hf.trans hc⟩, he⟩
  intro hy
  have inhab : ∀ z, Ends a b e z → B h z := by
    intro z hz
    rcases (he z).mp hz with rfl | rfl
    · exact hh
    · exact hy
  exact outside h e ⟨inhab _ (Or.inl rfl), inhab _ (Or.inr rfl)⟩

/-- Conflicting edges at the same point are equal: use factor properness for
one heavy witness and exposure separation for different heavy witnesses. -/
theorem conflicts_disjoint (sym : ∀ ⦃x y⦄, x ≠ y → f x y = f y x)
    (distinct : ∀ e, a e ≠ b e)
    (hP : Proper (Ends a b) (fun e => f (a e) (b e)))
    (outside : ∀ h e, ¬ (B h (a e) ∧ B h (b e)))
    (sep : ∀ ⦃h g x y u v z⦄, h ≠ g → Ex B f k h x y → Ex B f k g u v →
      Pair x y z → Pair u v z → False)
    {e d : E} {z : P} (hed : e ≠ d) (hez : Ends a b e z) (hdz : Ends a b d z)
    (ce : Conflict B (Ends a b) (fun e => f (a e) (b e)) k e)
    (cd : Conflict B (Ends a b) (fun e => f (a e) (b e)) k d) : False := by
  obtain ⟨h, x, hex, hhx, hce⟩ := ce
  obtain ⟨g, u, hdu, hgu, hcd⟩ := cd
  classical
  by_cases hhg : h = g
  · subst g
    exact hP hed hez hdz (hce.trans hcd.symm)
  · obtain ⟨y, he, heq⟩ := conflict_exposed sym distinct outside hex hhx hce
    obtain ⟨v, hd, hdq⟩ := conflict_exposed sym distinct outside hdu hgu hcd
    exact sep hhg he hd ((heq z).mp hez) ((hdq z).mp hdz)

/-- Local-exposure criterion for reserve-color surgery, with no additive,
augmented-line, or global freshness assumptions. -/
theorem local_exposure_surgery {r : C}
    (sym : ∀ ⦃x y⦄, x ≠ y → f x y = f y x)
    (inj : ∀ ⦃x y z⦄, x ≠ y → x ≠ z → f x y = f x z → y = z)
    (distinct : ∀ e, a e ≠ b e)
    (unique : ∀ ⦃e d⦄, (∀ z, Ends a b e z ↔ Ends a b d z) → e = d)
    (outside : ∀ h e, ¬ (B h (a e) ∧ B h (b e)))
    (partner : ∀ h x, B h x → ∃ y, x ≠ y ∧ f x y = k h)
    (linear : ∀ ⦃h g x y⦄, h ≠ g → B h x → B g x → B h y → B g y → x = y)
    (free : ∀ ⦃h g x y⦄, Ex B f k h x y → k g = k h → B g x → B g y → False)
    (sep : ∀ ⦃h g x y u v z⦄, h ≠ g → Ex B f k h x y → Ex B f k g u v →
      Pair x y z → Pair u v z → False)
    (hHr : ∀ h, k h ≠ r) (hPr : ∀ e, f (a e) (b e) ≠ r) :
    Proper (Sum.elim B (Ends a b))
      (Sum.elim k (repaired B (Ends a b) (fun e => f (a e) (b e)) k r)) := by
  have hP := ordinary_proper sym inj distinct unique
  exact reserve_color_surgery (heavy_proper partner linear free sep) hP hHr hPr
    (by
      intro _ _ _ hed he hd ce cd
      exact conflicts_disjoint sym distinct hP outside sep hed he hd ce cd)

end
end Erdos19.LocalExposure

#print axioms Erdos19.LocalExposure.Pair
#print axioms Erdos19.LocalExposure.Ends
#print axioms Erdos19.LocalExposure.Ex
#print axioms Erdos19.LocalExposure.orient_edge
#print axioms Erdos19.LocalExposure.ordinary_proper
#print axioms Erdos19.LocalExposure.heavy_proper
#print axioms Erdos19.LocalExposure.conflict_exposed
#print axioms Erdos19.LocalExposure.conflicts_disjoint
#print axioms Erdos19.LocalExposure.local_exposure_surgery
