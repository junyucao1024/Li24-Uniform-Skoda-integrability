module

public import UniformSkoda.Snc.FibrePotential
public import UniformSkoda.Integration.Estimate

/-!
# Theorem 2.9 on the fibres via integration by parts

With the fixed ambient Kähler metric, the integral propagation argument
gives the uniform slice estimates. The original fibre measures are
pushed forward only when applying the corresponding ambient estimate.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc

variable {E X I ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [MeasurableSpace X] [BorelSpace X]
    [Fintype I] {n : ℕ} {S : Family E X I (n + 1)} {G : S.AmbientMetric}

/-- Theorem 2.9 for a given finite cover, using the signed integral
argument of §2.3 and integrals on the fibres throughout the statement. -/
theorem theorem_2_9_cover_on_fibres_by_parts (hg : G.HasPotentials) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) (μ : ∀ t : ℂ, Measure (S.fibre t))
    (s : Finset ι) (P : ι → S.Polydisc)
    (hV : ∀ i ∈ s, ∃ V ∈ S.frames, MapsTo (P i).map (closedBall 0 1) V.domain)
    (U : ι → ℂ → Set X)
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ i ∈ s, U i t)
    (hμ : ∀ i ∈ s, ∃ R C : ℝ, 0 < R ∧ R < 1 ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in Subtype.val ⁻¹' U i t, f x.val ∂μ t) ≤
          ENNReal.ofReal (C / logLength t ^ S.exponent a) *
            ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / (P i).a) z‖ ≤ R ∧
              (P i).map (cartesianFibre (t / (P i).a) z) ∈ U i t},
              independentWeight (t / (P i).a) (a ∘ (P i).label) z * polarDensity z *
                f ((P i).map (cartesianFibre (t / (P i).a) z))) :
    ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
        (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  simp only [Family.fibre_estimate_iff]
  refine theorem_2_9_cover_by_parts hg a ha hz (fun t => (μ t).map Subtype.val) s P hV U hcov ?_
  simpa only [Family.lintegral_map_fibre_piece] using hμ

/-- Li §§2.1–2.6. The proof by integration by parts gives the same
fibrewise quantifiers, with radii and charts chosen before the weights
or measures in the density tests. -/
theorem theorem_2_9_on_fibres_by_parts (hg : G.HasPotentials) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : Finset I → ℝ) (s : Finset S.Polydisc),
      (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧ (∀ P ∈ s, P.Framed) ∧
      (∀ J ∈ S.strata, S.region ρ J ⊆ ⋃ P ∈ s, ⋃ (_ : P.labels = J), P.piece ρ) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ) ∧
      ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → (∃ i, a i = 0) → ∀ μ : ∀ t : ℂ, Measure (S.fibre t),
        (∀ P ∈ s, P.StratumBound ρ a (fun t => (μ t).map Subtype.val)) →
        ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
          ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
            (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  obtain ⟨ρ, s, hρ, hs, hr, hc, h⟩ := theorem_2_9_strata_by_parts hg hε
  refine ⟨ρ, s, hρ, hs, hr, hc, ?_⟩
  intro a ha hz μ hμ
  simp only [Family.fibre_estimate_iff]
  exact h a ha hz (fun t => (μ t).map Subtype.val) hμ

end UniformSkoda.Snc
