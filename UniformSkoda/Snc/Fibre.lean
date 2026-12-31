module

public import UniformSkoda.Snc.FibrePotential
public import UniformSkoda.Snc.StrataCover

/-!
# Li's Theorem 2.9 on the original fibres

The measures are given separately on each fibre, without a joint
measurability condition in the parameter. The normalized singular
potentials and the conclusion involve only points of that fibre.
The same radii and finite charts work for all weights and all measures
satisfying (4) on their respective pieces.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc

variable {E X I ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] {d : ℕ}

section Cover

variable [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Theorem 2.9 for a prescribed finite cover. Both the integral on
each piece in (4) and the final integral use the given fibre measure. -/
theorem theorem_2_9_cover_on_fibres (S : Family E X I d) (a : I → ℝ)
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
  refine theorem_2_9_cover S a ha hz (fun t => (μ t).map Subtype.val) s P hV U hcov ?_
  simpa only [Family.lintegral_map_fibre_piece] using hμ

end Cover

variable [MetricSpace X] [ChartedSpace E X] [MeasurableSpace X] [BorelSpace X]

/-- The local bound (4) with the pushforward along the fibre inclusion
is precisely a bound for the integral over its preimage in the fibre. -/
theorem Family.Polydisc.stratumBound_map_fibre_iff {S : Family E X I d} (P : S.Polydisc)
    (ρ : Finset I → ℝ) (a : I → ℝ) (μ : ∀ t : ℂ, Measure (S.fibre t)) :
    P.StratumBound ρ a (fun t => (μ t).map Subtype.val) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in Subtype.val ⁻¹' P.piece ρ, f x.val ∂μ t) ≤
          ENNReal.ofReal (C / logLength t ^ S.exponent a) *
            ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / P.a) z‖ < 1 / ↑(2 : ℕ) ∧
                P.map (cartesianFibre (t / P.a) z) ∈ S.region ρ P.labels},
              independentWeight (t / P.a) (a ∘ P.label) z * polarDensity z *
                f (P.map (cartesianFibre (t / P.a) z)) := by
  simp only [Family.Polydisc.StratumBound, Family.lintegral_map_fibre_piece]

/-- Li §§2.1 and 2.6, Theorem 2.9. First fix the strata and charts.
Then for each weight vector and each family of measures on the actual
fibres satisfying (4), obtain constants uniform in both the parameter
and the singular potential. -/
theorem theorem_2_9_on_fibres (S : Family E X I d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : Finset I → ℝ) (s : Finset S.Polydisc),
      (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧ (∀ P ∈ s, P.Framed) ∧
      (∀ J ∈ S.strata, S.region ρ J ⊆ ⋃ P ∈ s, ⋃ (_ : P.labels = J), P.piece ρ) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ) ∧
      ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → (∃ i, a i = 0) → ∀ μ : ∀ t : ℂ, Measure (S.fibre t),
        (∀ P ∈ s, P.StratumBound ρ a (fun t => (μ t).map Subtype.val)) →
        ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
          ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
            (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  obtain ⟨ρ, s, hρ, hs, hr, hc, h⟩ := theorem_2_9_strata S hε
  refine ⟨ρ, s, hρ, hs, hr, hc, ?_⟩
  intro a ha hz μ hμ
  simp only [Family.fibre_estimate_iff]
  exact h a ha hz (fun t => (μ t).map Subtype.val) hμ

end UniformSkoda.Snc
