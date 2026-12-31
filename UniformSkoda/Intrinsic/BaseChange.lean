module

public import UniformSkoda.Intrinsic
public import UniformSkoda.Intrinsic.Parameter
public import UniformSkoda.Intrinsic.Scaling

/-!
# Uniform Skoda integrability under a holomorphic change of parameter

Li §3.2, with both the probability measure and the potential defined
on the original complex fibre. A nonconstant analytic germ can have
arbitrary ramification at zero. At each small nonzero source parameter
the Jacobian factor cancels in (2). All choices of coordinates and
generators therefore use the same probability on each original fibre.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open UniformSkoda.Punctured UniformSkoda.Polarization
open scoped ENNReal Topology

namespace UniformSkoda.Punctured.ComplexFibre
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {d n m : ℕ}
    (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π) (A : CurveChart s)

/-- Equations (1) and (2) at the original base value `φ τ`. The
potentials use the length in the new base parameter `τ`. -/
@[expose] def ChangeEstimate (n m : ℕ) (φ : ℂ → ℂ) (b : ℝ) : Prop :=
  ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
    ∀ τ : ℂ, 0 < ‖τ‖ → ‖τ‖ < δ →
      φ τ ≠ 0 ∧ φ τ ∈ A.chart.source ∧ A.chart (φ τ) ≠ p ∧
      deriv φ τ ≠ 0 ∧ (∃ ρ, Paper.InverseAt φ ρ τ) ∧
      CalabiYau π A n (φ τ) (probability π A n (φ τ)) ∧
      (∀ η : GlobalGenerator (complexBase π) (n + 1),
        ∃ ν ντ : Measure (ComplexFibre π (A.chart (φ τ))),
          (∀ ν', RawVolume A η (φ τ) ν' ↔ ν' = ν) ∧
          (∀ ρ, Paper.InverseAt φ ρ τ → ∀ ν', RawVolumeIn A η (φ τ) ρ ν' ↔ ν' = ντ) ∧
          ντ = ENNReal.ofReal (‖deriv φ τ‖ ^ 2) • ν ∧
          0 < ν univ ∧ ν univ < ∞ ∧ 0 < ντ univ ∧ ντ univ < ∞ ∧
          normalizedMeasure ν = probability π A n (φ τ) ∧
          normalizedMeasure ντ = probability π A n (φ τ)) ∧
      ∀ u : ComplexFibre π (A.chart (φ τ)) → EReal,
        ScaledNormalized e he m (b / logLength τ) u →
        (∫⁻ x, Skoda.exponentialWeight α (u x) ∂probability π A n (φ τ)) ≤ ENNReal.ofReal C

variable {e he A} [IsProper π] [IsImmersion e]

theorem probability_map {t : ℂ} {μ : Measure (Point d)}
    (hs : p s = 0) (hU : t ∈ A.chart.source) (hn : t ≠ 0)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1)))
    (h : ProbabilityAt (graph π e he) A n t μ) :
    CalabiYau π A n t (probability π A n t) ∧
      (probability π A n t).map (toProjective e he) = μ := by
  obtain ⟨ρ, hρ, hm⟩ := exists_probability hs hU hn hη h
  have hc := (calabiYau_iff_probability e he hs hU hn).mpr hρ
  rw [← hc.eq_probability]
  exact ⟨hc, hm⟩

theorem changeEstimate {μ : ℂ → Measure (Point d)} {φ : ℂ → ℂ} {b : ℝ}
    (h : BaseChangeEstimate (graph π e he) A n m μ φ b) (hs : p s = 0)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) (hf : AnalyticAt ℂ φ 0) :
    ChangeEstimate e he A n m φ b := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := h
  obtain ⟨ε, hε, hf'⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  refine ⟨min δ ε, α, C, lt_min hδ hε, hα, hC, ?_⟩
  intro τ ht ht'
  obtain ⟨hδτ, hετ⟩ := lt_min_iff.mp ht'
  obtain ⟨hn, ha, hp, hd, hi, hvol, hu⟩ := h τ ht hδτ
  obtain ⟨hc, heq⟩ := probability_map hs ha hn hη hvol.probabilityAt
  have haf := hf' (y := τ) (by rwa [dist_zero_right])
  refine ⟨hn, ha, hp, hd, hi, hc, (hc.baseChange haf hd).2, ?_⟩
  intro u hpsi
  obtain ⟨v, hv, rfl⟩ := hpsi.exists_extension
  rw [fibre_graph] at hu
  have hnull := hvol.2.1
  rw [fibre_graph] at hnull
  have hres : (μ (φ τ)).restrict (projectiveFibre π e (A.chart (φ τ))) = μ (φ τ) :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)
  have bound := hu v hv
  rw [hres, ← heq, (measurableEmbedding_toProjective e he hs ha hn).lintegral_map] at bound
  exact bound

end UniformSkoda.Punctured.ComplexFibre

namespace UniformSkoda.Intrinsic
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The original family determines one probability for each small
base value. All choices of sections, ramification and positive scale
use it. The bound is uniform in the parameter and potential. -/
theorem theorem_1_3_baseChange {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {ι : Type} {L : Bundle Z ι} {n : ℕ}
    (π : Z ⟶ (curve p).toScheme) [IsProper π]
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n π] (hL : L.Ample)
    (hc : ∀ q, q ≠ p → ConnectedFibre π q)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (L.Embedding (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ e : L.Embedding (complexBase π) m,
        ∀ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 → φ 0 = 0 →
          (¬ ∀ᶠ z in 𝓝 (0 : ℂ), φ z = 0) → ∀ b : ℝ, 0 < b →
            ComplexFibre.ChangeEstimate e.map e.projection_eq A n m φ b := by
  obtain ⟨s, A, hA, hs, hE, h⟩ := theorem_1_3_ample_baseChange π hL hc hη
  refine ⟨s, A, hA, hs, hE, ?_⟩
  intro m hm e φ hf h0 hn b hb
  obtain ⟨_, hμ⟩ := h m hm e
  exact ComplexFibre.changeEstimate (hμ φ hf h0 hn b hb) hs hη hf

end UniformSkoda.Intrinsic
