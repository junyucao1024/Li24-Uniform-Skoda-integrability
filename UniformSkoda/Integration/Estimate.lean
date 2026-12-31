module

public import UniformSkoda.Integration.Torus
public import UniformSkoda.Integration.FromSlices
public import UniformSkoda.Snc.StrataCover

/-!
# Theorem 2.9 by the signed integral argument

These variants use the ambient Kähler metric in the propagation of
bounds. A single central box on each chart supplies all torus means
and the starting points for the local estimates. The weights and
the quantified conclusions are the same as for the general theorem.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc

variable {E X I ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [MeasurableSpace X] [BorelSpace X]
    [Fintype I] {n : ℕ} {S : Family E X I (n + 1)} {G : S.AmbientMetric}

/-- The finite cover version with propagation by integration by parts. -/
theorem theorem_2_9_cover_by_parts (hg : G.HasPotentials)
    (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) (μ : ℂ → Measure X)
    (s : Finset ι) (P : ι → S.Polydisc)
    (hV : ∀ i ∈ s, ∃ V ∈ S.frames, MapsTo (P i).map (closedBall 0 1) V.domain)
    (U : ι → ℂ → Set X)
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ i ∈ s, U i t)
    (hμ : ∀ i ∈ s, ∃ R C : ℝ, 0 < R ∧ R < 1 ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in S.fibre t ∩ U i t, f x ∂μ t) ≤
          ENNReal.ofReal (C / logLength t ^ S.exponent a) *
            ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / (P i).a) z‖ ≤ R ∧
              (P i).map (cartesianFibre (t / (P i).a) z) ∈ U i t},
              independentWeight (t / (P i).a) (a ∘ (P i).label) z * polarDensity z *
                f ((P i).map (cartesianFibre (t / (P i).a) z))) :
    ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ u : X → EReal, S.Normalized t u →
        (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A :=
  theorem_2_9_cover_of_slices S (fun _ hc => (hg.centreBound hc).slice_point hc)
    a ha hz μ s P hV U hcov hμ

/-- Theorem 2.9 with any fixed finite family of framed charts whose
stratum pieces cover the nearby fibres. -/
theorem theorem_2_9_given_strata_by_parts (hg : G.HasPotentials)
    {ρ : Finset I → ℝ} {s : Finset S.Polydisc}
    (hs : ∀ P ∈ s, P.Framed)
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0)
    {μ : ℂ → Measure X} (hμ : ∀ P ∈ s, P.StratumBound ρ a μ) :
    ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ u : X → EReal, S.Normalized t u →
        (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  refine theorem_2_9_cover_by_parts hg a ha hz μ s id hs (fun P _ => P.piece ρ) hcov ?_
  intro P hP
  obtain ⟨C, hC, hb⟩ := hμ P hP
  refine ⟨1/2, C, by norm_num, by norm_num, hC, ?_⟩
  filter_upwards [hb] with t ht
  intro f hf
  refine (ht f hf).trans (mul_le_mul_right (lintegral_mono_set ?_) _)
  intro z hz'
  exact ⟨hz'.1, hz'.2.1.le, ⟨_, mem_ball_zero_iff.mpr hz'.2.1, rfl⟩, hz'.2.2⟩

/-- Theorem 2.9. The charts and radii are selected before assigning
the weights or choosing the measures in (4). -/
theorem theorem_2_9_strata_by_parts (hg : G.HasPotentials) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : Finset I → ℝ) (s : Finset S.Polydisc),
      (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧ (∀ P ∈ s, P.Framed) ∧
      (∀ J ∈ S.strata, S.region ρ J ⊆ ⋃ P ∈ s, ⋃ (_ : P.labels = J), P.piece ρ) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ) ∧
      ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → (∃ i, a i = 0) → ∀ μ : ℂ → Measure X,
        (∀ P ∈ s, P.StratumBound ρ a μ) →
        ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
          ∀ u : X → EReal, S.Normalized t u →
            (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  obtain ⟨ρ, hρ, hle⟩ := S.exists_adapted_radii hε
  obtain ⟨s, hs, hreg, hcov⟩ := hρ.exists_finite
  refine ⟨ρ, s, fun J => ⟨hρ.1 J, hle J⟩, hs, hreg, hcov, ?_⟩
  intro a ha hz μ hμ
  exact theorem_2_9_given_strata_by_parts hg hs hcov ha hz hμ

end UniformSkoda.Snc
