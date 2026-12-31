module

public import UniformSkoda.Original
public import UniformSkoda.MongeAmpere.Scheme
public import UniformSkoda.MongeAmpere.Uniform

/-!
# Li 1.4 on the original algebraic family

The inputs in this file are exactly those of the corresponding
Theorem 1.3 statements. The estimates of §3.3 are applied on the
complex points of each given fibre. In particular there is no input
of a metric, smooth probability, uniform Sobolev inequality or bound
for the unknown function.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MeasureTheory Filter Set
open Stacks.Ample
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Punctured UniformSkoda.Polarization
open UniformSkoda.Canonical UniformSkoda.Connected
open scoped ENNReal Topology UniformSkoda.Reduction.Projective

namespace UniformSkoda.Original

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {n : ℕ} (π : Z ⟶ (curve p).toScheme)
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n π] {L : Z.Modules} [IsInvertibleModule Z L]

/-- On every sufficiently small punctured fibre, equation (2)
has smooth positive density in charts adapted to the given immersion. -/
theorem fibre_atlas (hp : AlgebraicGeometry.IsProjective π)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    {s : R} (A : CurveChart s) (hA : A.chart 0 = p)
    {m : ℕ} (e : Sheaf.Embedding L (complexBase π) m) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < r → A.chart t ≠ p →
      T2Space (ComplexFibre π (A.chart t)) ∧ CompactSpace (ComplexFibre π (A.chart t)) ∧
      ConnectedSpace (ComplexFibre π (A.chart t)) ∧
      ∀ μ, EquationTwo π A n t μ →
        MongeAmpere.VolumeAtlas n (ComplexFibre.toProjective e.map e.projection_eq) μ := by
  have := isProper_of_isProjective hp
  obtain ⟨hs, _⟩ := smooth_dimension_of_spec (n := 1) (T := ℂ) (B := R) inferInstance
  have hc' (q) (hq : q ≠ p) : ConnectedFibre π q :=
    (connectedFibre_iff_pullback π q hq).mpr (hc q hq)
  obtain ⟨r, hr, hreg⟩ := Metric.mem_nhdsWithin_iff.mp
    (ComplexFibre.eventually_atlas (n := n) e.map e.projection_eq A hA hc')
  refine ⟨r, hr, ?_⟩
  intro t ht htr htp
  have hj := ComplexFibre.isEmbedding_toProjective (q := A.chart t) e.map e.projection_eq
  have : T2Space (ComplexFibre π (A.chart t)) := hj.t2Space
  have := ComplexFibre.compactSpace_of_immersion e.map e.projection_eq htp
  have : ConnectedSpace (ComplexFibre π (A.chart t)) := hc' _ htp
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro μ hμ
  obtain ⟨Ω⟩ := hμ.2.1
  obtain ⟨ν, he, hν, hf, hnorm⟩ := hμ.2.2 Ω
  have ha := hreg (a := t) ⟨mem_ball_zero_iff.mpr htr, norm_pos_iff.mp ht⟩
    (generator Ω) ν ((he ν).mpr rfl) hν hf
  change normalizedMeasure ν = μ at hnorm
  rw [hnorm] at ha
  exact ha

/-- The family construction needed for §3.3. The bound is chosen
before the parameter. The background can use a different logarithmic
scale, as needed after a ramified change of parameter. -/
theorem from_skoda (hp : AlgebraicGeometry.IsProjective π)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    {s : R} (A : CurveChart s) (hA : A.chart 0 = p)
    {m : ℕ} (hm : 0 < m) (e : Sheaf.Embedding L (complexBase π) m)
    {α B : ℝ} (hα : 0 < α) (hB : 0 < B) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < r → A.chart t ≠ p →
      ∀ τ : ℂ, 0 < logLength τ → ∀ μ, EquationTwo π A n t μ →
        (∀ u : ComplexFibre π (A.chart t) → EReal,
          ComplexFibre.Normalized e.map e.projection_eq m τ u →
          (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal B) →
        MongeAmpere.CalabiYauBound n (ComplexFibre.toProjective e.map e.projection_eq)
          m τ μ C := by
  obtain ⟨r, hr, hreg⟩ := fibre_atlas (n := n) π hp hc A hA e
  obtain ⟨C, hC, hb⟩ := MongeAmpere.uniform.{0} n hα hB
  refine ⟨r, C, hr, hC, ?_⟩
  intro t ht htr htp τ hτ μ hμ hu
  obtain ⟨hT, hK, hcon, ha⟩ := hreg t ht htr htp
  have := hμ.1
  have hj := ComplexFibre.isEmbedding_toProjective (q := A.chart t) e.map e.projection_eq
  exact hb (ha μ hμ) hj.continuous hm hτ fun _ ha' hΩ => ComplexFibre.smooth_skoda ha' hΩ hu

/-- Theorem 1.4 for a specified parameter and fixed linear system.
For every measure defined by (2), the metric is constructed and the
assertion covers all normalized solutions in arbitrary local charts. -/
theorem theorem_1_4_parameter (hp : AlgebraicGeometry.IsProjective π)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (SheafOfModules.unit Z.ringCatSheaf ≅
      (complexBase π).relativeDifferentialForms ((n + 1 : ℕ) : ℤ)))
    {s : R} (A : CurveChart s) (hA : A.chart 0 = p)
    {m : ℕ} (hm : 0 < m) (e : Sheaf.Embedding L (complexBase π) m) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧
      ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
        (∀ μ, EquationTwo π A n t μ ↔ μ = ComplexFibre.probability π A n t) ∧
        ∀ μ, EquationTwo π A n t μ →
          MongeAmpere.CalabiYauBound n (ComplexFibre.toProjective e.map e.projection_eq)
            m t μ C := by
  obtain ⟨δ, α, B, hδ, hd, hα, hB, h⟩ := theorem_1_3_parameter π hp hc hη A hA hm e
  obtain ⟨r, C, hr, hC, hb⟩ := from_skoda (n := n) π hp hc A hA hm e hα hB
  refine ⟨min δ r, C, lt_min hδ hr, (min_le_left _ _).trans hd, hC, ?_⟩
  intro t ht hmin
  obtain ⟨htδ, htr⟩ := lt_min_iff.mp hmin
  obtain ⟨htA, htp, hprob, -, hu⟩ := h t ht htδ
  have hl : 0 < logLength t := neg_pos.mpr (Real.log_neg ht (htδ.trans_le hd))
  exact ⟨htA, htp, hprob, fun μ hμ => hb t ht htr htp t hl μ hμ (hu μ hμ)⟩

/-- Joint form of Theorems 1.3 and 1.4. As in §3.2 the Skoda exponent
can be fixed before choosing any of the projective immersions. The
radius and the two bounds may depend on this final choice. -/
theorem theorem_1_4_uniform (hp : AlgebraicGeometry.IsProjective π) (hL : IsAmple Z L)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (SheafOfModules.unit Z.ringCatSheaf ≅
      (complexBase π).relativeDifferentialForms ((n + 1 : ℕ) : ℤ))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (Sheaf.Embedding L (complexBase π) m)) ∧
      ∃ α : ℝ, 0 < α ∧ ∀ m : ℕ, 0 < m → ∀ e : Sheaf.Embedding L (complexBase π) m,
        ∃ δ B C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < B ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
          t ∈ A.chart.source ∧ A.chart t ≠ p ∧
          (∀ μ, EquationTwo π A n t μ ↔ μ = ComplexFibre.probability π A n t) ∧
          ∀ μ, EquationTwo π A n t μ →
            (∀ u : ComplexFibre π (A.chart t) → EReal,
              ComplexFibre.Normalized e.map e.projection_eq m t u →
              (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal B) ∧
            MongeAmpere.CalabiYauBound n (ComplexFibre.toProjective e.map e.projection_eq)
              m t μ C := by
  obtain ⟨s, A, hA, h0, he, α, hα, h⟩ := theorem_1_3_uniform π hp hL hc hη
  refine ⟨s, A, hA, h0, he, α, hα, ?_⟩
  intro m hm e
  obtain ⟨δ, B, hδ, hd, hB, hu⟩ := h m hm e
  obtain ⟨r, C, hr, hC, hb⟩ := from_skoda (n := n) π hp hc A hA hm e hα hB
  refine ⟨min δ r, B, C, lt_min hδ hr, (min_le_left _ _).trans hd, hB, hC, ?_⟩
  intro t ht hmin
  obtain ⟨htδ, htr⟩ := lt_min_iff.mp hmin
  obtain ⟨htA, htp, hprob, -, -, hv⟩ := hu t ht htδ
  have hl : 0 < logLength t := neg_pos.mpr (Real.log_neg ht (htδ.trans_le hd))
  exact ⟨htA, htp, hprob, fun μ hμ => ⟨hv μ hμ, hb t ht htr htp t hl μ hμ (hv μ hμ)⟩⟩

/-- On a fixed immersion the exponential integrability of (1) for the
probability (2) supplies the Calabi–Yau bound of (3). This implication
is common to the two proofs of Theorem 1.3. -/
theorem bound_for_embedding (hp : AlgebraicGeometry.IsProjective π)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    {s : R} (A : CurveChart s) (hA : A.chart 0 = p)
    {m : ℕ} (hm : 0 < m) (e : Sheaf.Embedding L (complexBase π) m)
    (hest : ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
      ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
        EquationTwo π A n t (ComplexFibre.probability π A n t) ∧
        ∀ u : ComplexFibre π (A.chart t) → EReal,
          ComplexFibre.Normalized e.map e.projection_eq m t u →
          (∫⁻ x, Skoda.exponentialWeight α (u x) ∂ComplexFibre.probability π A n t) ≤
            ENNReal.ofReal C) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      t ∈ A.chart.source ∧ A.chart t ≠ p ∧
      EquationTwo π A n t (ComplexFibre.probability π A n t) ∧
      MongeAmpere.CalabiYauBound n (ComplexFibre.toProjective e.map e.projection_eq)
        m t (ComplexFibre.probability π A n t) C := by
  obtain ⟨δ, α, B, hδ, hα, hB, h⟩ := hest
  obtain ⟨r, C, hr, hC, hb⟩ := from_skoda (n := n) π hp hc A hA hm e hα hB
  refine ⟨min 1 (min δ r), C, lt_min zero_lt_one (lt_min hδ hr), min_le_left _ _, hC, ?_⟩
  intro t ht hmin
  obtain ⟨ht1, ht'⟩ := lt_min_iff.mp hmin
  obtain ⟨htδ, htr⟩ := lt_min_iff.mp ht'
  obtain ⟨htA, htp, hμ, hu⟩ := h t ht htδ
  have hl : 0 < logLength t := neg_pos.mpr (Real.log_neg ht ht1)
  exact ⟨htA, htp, hμ, hb t ht htr htp t hl _ hμ hu⟩

/-- Li, Theorem 1.4. For every fixed projective immersion given by
sections of a positive power of the polarization, a single constant
bounds the normalized Calabi–Yau potentials on all sufficiently small
nonzero fibres, both pointwise and in the essential supremum norm. -/
theorem theorem_1_4 (hp : AlgebraicGeometry.IsProjective π) (hL : IsAmple Z L)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (SheafOfModules.unit Z.ringCatSheaf ≅
      (complexBase π).relativeDifferentialForms ((n + 1 : ℕ) : ℤ))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (Sheaf.Embedding L (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ e : Sheaf.Embedding L (complexBase π) m,
        ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
          t ∈ A.chart.source ∧ A.chart t ≠ p ∧
          EquationTwo π A n t (ComplexFibre.probability π A n t) ∧
          MongeAmpere.CalabiYauBound n (ComplexFibre.toProjective e.map e.projection_eq)
            m t (ComplexFibre.probability π A n t) C := by
  obtain ⟨s, A, hA, h0, he, h⟩ := theorem_1_3 π hp hL hc hη
  exact ⟨s, A, hA, h0, he, fun m hm e =>
    bound_for_embedding π hp hc A hA hm e (h m hm e)⟩

end UniformSkoda.Original
