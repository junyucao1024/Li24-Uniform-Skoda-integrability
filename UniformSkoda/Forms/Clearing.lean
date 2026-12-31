module

public import UniformSkoda.Forms.Frames

/-!
# The relative volume and the pole of the pulled-back form

Li, §§3.1–3.2. On a single adapted chart of the modification the top
coefficient of the original form is nonzero off the axes. Its product
with a power of the full (possibly nonreduced) parameter is holomorphic
on the whole chart. Thus the local order estimates apply to this given
form without assuming any order of vanishing on a model.
-/

public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped Manifold ContDiff

namespace UniformSkoda.Reduction.Modification.Uniformization

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {d : ℕ}
  {B : Modification M S t d} {L : B.Uniformization}
  {Ω : CanonicalForm M S t d} {a : MonomialChart B.π}

/-- Pullback of an ambient expression, in the chosen order of the coordinates. -/
theorem differentiableOn_numerator (ha : a ∈ L.R.atlas) {x : S}
    (hx : MapsTo (Subtype.val ∘ B.f ∘ a.c.map) (ball 0 1) (Ω.domain x)) :
    DifferentiableOn ℂ
      ((Ω.patch x).numerator (L.analytic a ha).1 (Subtype.val ∘ B.f ∘ a.c.map))
      (ball 0 1) := by
  refine (Ω.patch x).differentiableOn_numerator _ _ isOpen_ball ?_ ?_
  · intro i
    exact (contMDiffOn_iff_contDiffOn.mp
      ((Ω.analytic_a x i).comp (L.analyticOn a ha) hx)).differentiableOn (by simp)
  · intro i
    exact contMDiffOn_iff_contDiffOn.mp ((Ω.analytic_coord x i).comp (L.analyticOn a ha) hx)

/-- In each subordinate chart, the graph formula holds with a single
coefficient whose poles can be cleared by the original parameter. -/
theorem Subordinate.graph_data [MeasurableSpace S] {vol : ℂ → Measure S}
    (h : L.Subordinate Ω) (hv : Ω.IsVolume vol) (ha : a ∈ L.R.atlas) :
    ∃ (g G : Ambient a.c.p a.c.q → ℂ) (k : ℤ),
      DifferentiableOn ℂ G (ball 0 1) ∧
      (∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) → g w ≠ 0) ∧
      (∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) →
        G w = (a.c.a * ∏ i, w.1 i ^ a.m i) ^ k * g w) ∧
      GraphVolume vol (B.f ∘ a.c.map) a.c.a a.m g := by
  obtain ⟨x, hx⟩ := h a ha
  let f := B.f ∘ a.c.map
  have hd := (L.analytic a ha).1
  refine ⟨Ω.coefficient hd f, (Ω.patch x).numerator hd (Subtype.val ∘ f),
    (Ω.patch x).k, differentiableOn_numerator (Ω := Ω) ha hx, ?_, ?_, ?_⟩
  · intro w hw hn
    obtain ⟨hp, ht⟩ := L.parametrizes a ha w ⟨hw, hn⟩
    exact Ω.coefficient_ne hd f hp ht
  · intro w hw hn
    obtain ⟨hp, ht⟩ := L.parametrizes a ha w ⟨hw, hn⟩
    have he : t (f w) = a.c.a * ∏ i, w.1 i ^ a.m i := a.equation _ hw
    rw [Ω.coefficient_eq hd f hp ht (hx hw), FormPatch.coefficient, ← he, zpow_natCast]
    exact (mul_div_cancel₀ _ (pow_ne_zero _ ht)).symm
  · exact graphVolume_of_graphDensity (t := fun y : S => t y)
      (hv.mono fun _ hv' => hv'.2 hd f _ (Branches.isOpen_punctured _ _) (L.injOn a ha)
        (L.parametrizes a ha)) (a.positive none) (fun w hw => a.equation w hw.1)

end UniformSkoda.Reduction.Modification.Uniformization
