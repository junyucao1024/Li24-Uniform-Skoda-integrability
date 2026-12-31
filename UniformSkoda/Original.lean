module

public import UniformSkoda.OriginalSNC
public import UniformSkoda.Intrinsic.Sheaf
public import UniformSkoda.Intrinsic.FullSupport
public import UniformSkoda.Polarization.ChangeMetric
public import UniformSkoda.Canonical.Trivialization

/-!
# Uniform Skoda estimates for the hypotheses of Li §§1–2

For the semistable case the Kähler form is given by smooth strictly
plurisubharmonic potentials agreeing in Levi form on overlaps. We
construct the ambient metric and use the proof by integration by parts
in `UniformSkoda.OriginalSNC`.

In the algebraic case, projectivity, ampleness, tensor powers and the
canonical sheaf are the constructions of AxiomMath/Stacks. The only
triviality required is on the original, punctured total space.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace UniformSkoda.Original

open Snc

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Ample
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Punctured UniformSkoda.Polarization
open UniformSkoda.Canonical UniformSkoda.Connected

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {n : ℕ} (π : Z ⟶ (curve p).toScheme)

/-- Formula (2) on the original fibre. At least one trivialization of
the canonical sheaf must exist, and all yield the same probability. -/
@[expose] def EquationTwo {s : R} (A : CurveChart s) (n : ℕ) (t : ℂ)
    (μ : Measure (ComplexFibre π (A.chart t))) : Prop :=
  IsProbabilityMeasure μ ∧ Nonempty (structureModule Z ≅ forms (complexBase π) (n + 1)) ∧
    ∀ Ω : structureModule Z ≅ forms (complexBase π) (n + 1),
      ∃ ν : Measure (ComplexFibre π (A.chart t)),
        (∀ ν', ComplexFibre.RawVolume A (generator Ω) t ν' ↔ ν' = ν) ∧
        0 < ν univ ∧ ν univ < ∞ ∧ (ν univ)⁻¹ • ν = μ

/-- Formula (2) determines the probability uniquely even when used
independently of the hypotheses of Theorem 1.3. -/
theorem EquationTwo.unique {s : R} {A : CurveChart s} {t : ℂ}
    {μ ν : Measure (ComplexFibre π (A.chart t))}
    (hμ : EquationTwo π A n t μ) (hν : EquationTwo π A n t ν) : μ = ν := by
  obtain ⟨Ω⟩ := hμ.2.1
  obtain ⟨V, hV, _, _, rfl⟩ := hμ.2.2 Ω
  obtain ⟨W, hW, _, _, rfl⟩ := hν.2.2 Ω
  rw [(hW V).mp ((hV V).mpr rfl)]

/-- The probability in (2) charges every nonempty open subset of the
original complex fibre, directly from the graph tests and uniqueness. -/
theorem EquationTwo.isOpenPosMeasure {s : R} {A : CurveChart s} {t : ℂ}
    {μ : Measure (ComplexFibre π (A.chart t))} (hμ : EquationTwo π A n t μ) :
    μ.IsOpenPosMeasure := by
  obtain ⟨Ω⟩ := hμ.2.1
  obtain ⟨ν, hu, _, hf, rfl⟩ := hμ.2.2 Ω
  have hv : ComplexFibre.RawVolume A (generator Ω) t ν := (hu ν).mpr rfl
  exact hv.normalized_isOpenPosMeasure (fun ρ => (hu ρ).mp) hf

variable [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n π] {L : Z.Modules} [IsInvertibleModule Z L]

/-- On the given family, the absolute canonical sheaf is trivial precisely
when it has a generating form compatible on every affine open. -/
theorem canonical_trivial_iff :
    Nonempty (SheafOfModules.unit Z.ringCatSheaf ≅
      (complexBase π).relativeDifferentialForms ((n + 1 : ℕ) : ℤ)) ↔
    Nonempty (GlobalGenerator (complexBase π) (n + 1)) := by
  have := smooth_complexBase (n := n) π
  exact trivial_iff (complexBase π) (n + 1)

theorem equationTwo_iff {s : R} (A : CurveChart s) (t : ℂ)
    (μ : Measure (ComplexFibre π (A.chart t))) :
    EquationTwo π A n t μ ↔ ComplexFibre.CalabiYau π A n t μ := by
  have := smooth_complexBase (n := n) π
  constructor
  · rintro ⟨hμ, hΩ, h⟩
    refine ⟨hμ, (canonical_trivial_iff π).mp hΩ, fun η => ?_⟩
    obtain ⟨Ω, rfl⟩ := generator_surjective (complexBase π) (n + 1) η
    exact h Ω
  · exact fun h => ⟨h.1, (canonical_trivial_iff π).mpr h.2.1, fun Ω => h.2.2 (generator Ω)⟩

/-- The graph formula characterizes precisely the measure used in
the Skoda integral whenever a measure satisfying (2) exists. -/
theorem EquationTwo.eq_probability {s : R} {A : CurveChart s} {t : ℂ}
    {μ : Measure (ComplexFibre π (A.chart t))} (hμ : EquationTwo π A n t μ) :
    μ = ComplexFibre.probability π A n t :=
  ((equationTwo_iff π A t μ).mp hμ).eq_probability

/-- Li (1)–(2) for any given regular parameter and any chosen system
of sections inducing an immersion. The graph test determines one
probability, the zero potential is admissible, and the estimate holds
for every measure and potential satisfying these tests. -/
theorem theorem_1_3_parameter (hp : AlgebraicGeometry.IsProjective π)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (SheafOfModules.unit Z.ringCatSheaf ≅
      (complexBase π).relativeDifferentialForms ((n + 1 : ℕ) : ℤ)))
    {s : R} (A : CurveChart s) (hA : A.chart 0 = p)
    {m : ℕ} (hm : 0 < m) (e : Sheaf.Embedding L (complexBase π) m) :
    ∃ δ α C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < α ∧ 0 < C ∧
      ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
        (∀ μ, EquationTwo π A n t μ ↔ μ = ComplexFibre.probability π A n t) ∧
        ComplexFibre.Normalized (q := A.chart t) e.map e.projection_eq m t (fun _ => 0) ∧
        ∀ μ, EquationTwo π A n t μ → ∀ u : ComplexFibre π (A.chart t) → EReal,
          ComplexFibre.Normalized e.map e.projection_eq m t u →
          (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C := by
  have := isProper_of_isProjective hp
  obtain ⟨hs, _⟩ := smooth_dimension_of_spec (n := 1) (T := ℂ) (B := R) inferInstance
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := Intrinsic.theorem_1_3_parameter π A hA
    (fun q hq => (connectedFibre_iff_pullback π q hq).mpr (hc q hq))
    ((canonical_trivial_iff π).mp hη) m hm e.map e.projection_eq
  refine ⟨min δ 1, α, C, lt_min hδ zero_lt_one, min_le_right _ _, hα, hC, ?_⟩
  intro t ht hmin
  obtain ⟨htδ, ht1⟩ := lt_min_iff.mp hmin
  obtain ⟨htA, htp, hprob, hu⟩ := h t ht htδ
  have hμ := (equationTwo_iff π A t _).mpr hprob
  have := hμ.1
  have := nonempty_of_isProbabilityMeasure (ComplexFibre.probability π A n t)
  refine ⟨htA, htp, fun ν => ⟨fun hv => EquationTwo.unique π hv hμ, fun he => he.symm ▸ hμ⟩,
    ComplexFibre.normalized_zero e.map e.projection_eq hm (neg_pos.mpr (Real.log_neg ht ht1)), ?_⟩
  intro ν hv
  rw [EquationTwo.eq_probability π hv]
  exact hu

/-- Li §3.2, first paragraph, together with Theorem 1.3. Fix one
exponent for the polarization *before* specifying its power or any
sections. After this choice, every immersion given by sections has
its own radius and bound. Formula (2) gives a full-support probability
on the original fibre, independently of all these choices. -/
theorem theorem_1_3_uniform (hp : AlgebraicGeometry.IsProjective π) (hL : IsAmple Z L)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (SheafOfModules.unit Z.ringCatSheaf ≅
      (complexBase π).relativeDifferentialForms ((n + 1 : ℕ) : ℤ))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (Sheaf.Embedding L (complexBase π) m)) ∧
      ∃ α : ℝ, 0 < α ∧ ∀ m : ℕ, 0 < m → ∀ e : Sheaf.Embedding L (complexBase π) m,
        ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
          t ∈ A.chart.source ∧ A.chart t ≠ p ∧
          (∀ μ, EquationTwo π A n t μ ↔ μ = ComplexFibre.probability π A n t) ∧
          (ComplexFibre.probability π A n t).IsOpenPosMeasure ∧
          ComplexFibre.Normalized (q := A.chart t) e.map e.projection_eq m t (fun _ => 0) ∧
          ∀ μ, EquationTwo π A n t μ → ∀ u : ComplexFibre π (A.chart t) → EReal,
            ComplexFibre.Normalized e.map e.projection_eq m t u →
            (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C := by
  have := isProper_of_isProjective hp
  obtain ⟨⟨s, A, hA, h0⟩, he⟩ := Intrinsic.parameter_and_embeddings π hL
  obtain ⟨m, ⟨e⟩, hm⟩ := (he.and (eventually_gt_atTop 0)).exists
  obtain ⟨δ, α, C, hδ, hd, hα, hC, h⟩ := theorem_1_3_parameter π hp hc hη A hA hm e
  refine ⟨s, A, hA, h0, he, α, hα, ?_⟩
  intro k hk f
  obtain ⟨K, _, hK⟩ := e.scaled_relativePotential_bound f hm hk A h0
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp hK
  refine ⟨min δ r, Real.exp (2 * α * K) * C, lt_min hδ hr, (min_le_left _ _).trans hd,
    mul_pos (Real.exp_pos _) hC, ?_⟩
  intro t ht hmin
  obtain ⟨htδ, htr⟩ := lt_min_iff.mp hmin
  obtain ⟨htA, htp, hprob, hzero, hu⟩ := h t ht htδ
  have hb := hr' (a := t) ⟨mem_ball_zero_iff.mpr htr, norm_pos_iff.mp ht⟩
  have := hzero.nonempty
  have hlen : 0 < logLength t := neg_pos.mpr (Real.log_neg ht (htδ.trans_le hd))
  refine ⟨htA, htp, hprob, EquationTwo.isOpenPosMeasure π ((hprob _).mpr rfl),
    ComplexFibre.normalized_zero f.map f.projection_eq hk hlen, ?_⟩
  exact fun μ hμ _ hv => e.changeMetric_integral f htp hm hk hb hα μ (hu μ hμ) hv

/-- Li, Theorem 1.3. The inputs are a smooth projective family with
connected fibres over the punctured smooth affine curve, an ample
invertible sheaf and triviality of the absolute canonical sheaf.
For each fixed immersion by sections the same constants work for
every sufficiently small nonzero parameter and every normalized
singular potential. The probability measure is intrinsic to the fibre. -/
theorem theorem_1_3 (hp : AlgebraicGeometry.IsProjective π) (hL : IsAmple Z L)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (SheafOfModules.unit Z.ringCatSheaf ≅
      (complexBase π).relativeDifferentialForms ((n + 1 : ℕ) : ℤ))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (Sheaf.Embedding L (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ e : Sheaf.Embedding L (complexBase π) m,
        ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
          ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
            EquationTwo π A n t (ComplexFibre.probability π A n t) ∧
            ∀ u : ComplexFibre π (A.chart t) → EReal,
              ComplexFibre.Normalized e.map e.projection_eq m t u →
              (∫⁻ x, Skoda.exponentialWeight α (u x) ∂ComplexFibre.probability π A n t) ≤
                ENNReal.ofReal C := by
  obtain ⟨s, A, hA, h0, he, α, hα, hu⟩ := theorem_1_3_uniform π hp hL hc hη
  refine ⟨s, A, hA, h0, he, ?_⟩
  intro m hm e
  obtain ⟨δ, C, hδ, _, hC, h⟩ := hu m hm e
  refine ⟨δ, α, C, hδ, hα, hC, ?_⟩
  intro t ht hsmall
  obtain ⟨htA, htp, hprob, _, _, hu⟩ := h t ht hsmall
  have hμ := (hprob _).mpr rfl
  exact ⟨htA, htp, hμ, hu _ hμ⟩

/-- The same family and measure under finite holomorphic changes of
parameter, with the scaling in the new parameter. -/
theorem theorem_1_3_baseChange (hp : AlgebraicGeometry.IsProjective π) (hL : IsAmple Z L)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (SheafOfModules.unit Z.ringCatSheaf ≅
      (complexBase π).relativeDifferentialForms ((n + 1 : ℕ) : ℤ))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (Sheaf.Embedding L (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ e : Sheaf.Embedding L (complexBase π) m,
        ∀ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 → φ 0 = 0 →
          (¬ ∀ᶠ z in 𝓝 (0 : ℂ), φ z = 0) → ∀ b : ℝ, 0 < b →
            ComplexFibre.ChangeEstimate e.map e.projection_eq A n m φ b :=
  Intrinsic.theorem_1_3_sheaf_baseChange π hp hL hc ((canonical_trivial_iff π).mp hη)

end UniformSkoda.Original
