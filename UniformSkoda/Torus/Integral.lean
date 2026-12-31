module

public import UniformSkoda.Torus.Strip
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Integration of bounded-above PSH families with singularities

Work with the nonnegative deficits below a single finite upper bound.
Fatou gives lower semicontinuity of their integral. Tonelli exchanges
parameter integration with each angular submean, so the negative
integral is again PSH. This argument also includes families whose
average is identically minus infinity.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PshLines
open scoped ENNReal

namespace UniformSkoda.Torus

section Semicontinuity

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- Subtraction from an upper bound exchanges upper and lower
semicontinuity, including at a pole. -/
theorem lowerSemicontinuousOn_deficit {u : X → EReal} (hu : UpperSemicontinuousOn u U)
    {M : ℝ} (hm : ∀ x ∈ U, u x ≤ (M : EReal)) :
    LowerSemicontinuousOn (fun x => ((M : EReal) - u x).toENNReal) U := by
  intro x hx a ha
  have hn : (a : EReal) ≠ ⊤ :=
    mt EReal.coe_ennreal_eq_top_iff.mp (ne_top_of_lt ha)
  have h (z) (hz : z ∈ U) :
      a < ((M : EReal) - u z).toENNReal ↔ u z < (M : EReal) - a := by
    have h0 : 0 ≤ (M : EReal) - u z :=
      (EReal.sub_nonneg (.inl (EReal.coe_ne_top M)) (.inl (EReal.coe_ne_bot M))).mpr (hm z hz)
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_toENNReal h0,
      EReal.lt_sub_iff_add_lt (.inr hn) (.inr (EReal.coe_ennreal_ne_bot a)),
      EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ennreal_ne_bot a)) (.inl hn), add_comm]
  filter_upwards [hu x hx _ ((h x hx).mp ha), self_mem_nhdsWithin] with y hy hy'
  exact (h y hy').mpr hy

theorem upperSemicontinuousOn_negative {D : X → ℝ≥0∞} (h : LowerSemicontinuousOn D U) :
    UpperSemicontinuousOn (fun z => -(D z : EReal)) U := by
  intro x hx c hc
  by_cases hp : 0 < c
  · exact Eventually.of_forall fun z =>
      (EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg (D z))).trans_lt hp
  have h0 := EReal.neg_nonneg.mpr (not_lt.mp hp)
  have he (z) : -(D z : EReal) < c ↔ (-c).toENNReal < D z := by
    rw [EReal.neg_lt_comm, ← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_toENNReal h0]
  filter_upwards [h x hx _ ((he x).mp hc)] with y hy
  exact (he y).mpr hy

/-- Fatou on the subspace of admissible points. Only the sections
inside this subspace need be measurable. -/
theorem lowerSemicontinuousOn_lintegral [FirstCountableTopology X]
    {A : Type*} [MeasurableSpace A] (μ : Measure A) {D : X → A → ℝ≥0∞}
    (h : ∀ a, LowerSemicontinuousOn (fun z => D z a) U)
    (hm : ∀ z ∈ U, Measurable (D z)) :
    LowerSemicontinuousOn (fun z => ∫⁻ a, D z a ∂μ) U := by
  rw [← lowerSemicontinuous_restrict_iff, lowerSemicontinuous_iff_le_liminf]
  intro x
  exact le_trans (lintegral_mono fun a =>
    (lowerSemicontinuous_restrict_iff.mpr (h a)).le_liminf x)
    (lintegral_liminf_le (f := fun z : U => D z.val) (u := 𝓝 x) fun z => hm z.val z.property)

end Semicontinuity

section Negative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}

/-- Supermean inequalities for a nonnegative deficit are the ordinary
extended-real submean inequalities for its negative. -/
theorem psh_negative_of_supermean (hU : IsOpen U) {D : E → ℝ≥0∞}
    (hs : LowerSemicontinuousOn D U)
    (hd : ∀ x v : E, ∀ r : ℝ, 0 < r → affineClosedDisc x v r ⊆ U →
      (∫⁻ θ in Ioc 0 (2 * Real.pi), D (x + circleMap 0 r θ • v)) ≤
        ENNReal.ofReal (2 * Real.pi) * D x) :
    PlurisubharmonicOn (fun z => -(D z : EReal)) U := by
  let f := fun z => -(D z : EReal)
  have h0 (z) : f z ≤ (0 : EReal) := EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _)
  refine DiscPshOn.plurisubharmonicOn
    ⟨fun z _ => ne_top_of_lt ((h0 z).trans_lt EReal.zero_lt_top), upperSemicontinuousOn_negative hs, ?_⟩ hU
  intro x v r hr hsub C hc
  have h : circleDeficit f x v r 0 ≤
      ENNReal.ofReal (2 * Real.pi) * (((0 : ℝ) : EReal) - f x).toENNReal := by
    simpa [circleDeficit, f, sub_eq_add_neg] using hd x v r hr hsub
  by_cases hp : 0 ≤ C
  · have h' := (discSubmean_add_bound_iff (u := f) x v hr.le 0 C hp
      (fun z _ => by simpa using h0 z)).mpr h
    simpa only [zero_add] using h'
  · apply (discSubmean_add_bound_iff x v hr.le C (-C) (neg_nonneg.mpr (not_le.mp hp).le) hc).mp
    simpa only [add_neg_cancel] using h

end Negative

section Integral

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] (μ : Measure A) [SFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}

/-- The negative of the parameter integral of the deficits of a
jointly upper semicontinuous, uniformly bounded-above PSH family is PSH. -/
theorem psh_negative_lintegral (hU : IsOpen U) {f : E → A → EReal} {M : ℝ}
    (hf : ∀ a, PlurisubharmonicOn (fun z => f z a) U)
    (hc : UpperSemicontinuousOn (Function.uncurry f) (U ×ˢ univ))
    (hm : ∀ z ∈ U, ∀ a, f z a ≤ (M : EReal)) :
    PlurisubharmonicOn (fun z =>
      -((∫⁻ a, ((M : EReal) - f z a).toENNReal ∂μ) : EReal)) U := by
  let D := fun z a => ((M : EReal) - f z a).toENNReal
  have hd : LowerSemicontinuousOn (Function.uncurry D) (U ×ˢ univ) :=
    lowerSemicontinuousOn_deficit hc (fun z hz => hm z.1 hz.1 z.2)
  refine psh_negative_of_supermean hU (D := fun z => ∫⁻ a, D z a ∂μ)
    (lowerSemicontinuousOn_lintegral μ (fun a =>
      lowerSemicontinuousOn_deficit (hf a).upperSemicontinuousOn (fun z hz => hm z hz a)) ?_) ?_
  · intro z hz
    have h : LowerSemicontinuousOn (D z) univ :=
      hd.comp (g := fun a => (z, a)) (by fun_prop) (fun _ _ => ⟨hz, trivial⟩)
    exact (lowerSemicontinuousOn_univ_iff.mp h).measurable
  · intro x v r hr hsub
    let g := fun (θ : ℝ) (a : A) => D (x + circleMap 0 r θ • v) a
    have h : LowerSemicontinuousOn (Function.uncurry g) univ :=
      hd.comp (g := fun p : ℝ × A => (x + circleMap 0 r p.1 • v, p.2)) (by fun_prop)
        (fun p _ => ⟨hsub (circle_mem_affineClosedDisc x v hr.le p.1), trivial⟩)
    have hg := (lowerSemicontinuousOn_univ_iff.mp h).measurable
    rw [lintegral_lintegral_swap (f := g) hg.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun a => (hf a).discPshOn.submean x v r hr hsub M
      (fun y hy => hm y (hsub hy) a)

end Integral

end UniformSkoda.Torus
