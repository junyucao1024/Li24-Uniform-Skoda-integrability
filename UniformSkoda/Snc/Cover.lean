module

public import UniformSkoda.Integration.FromSlices

/-!
# Theorem 2.9 for a fixed finite family of adapted polydiscs

Li §2.6, (4). The coordinate neighbourhoods are fixed. The pieces on
which the measure bound is imposed can vary with the fibre parameter
and need not be disjoint. The same adapted chart may be used more than
once. Only its closed unit polydisc must lie in a single potential frame.
The bound uses an arbitrary smaller radius for each chart.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc

variable {E X I ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [Fintype I] {d : ℕ}

/-- Li, Theorem 2.9. A fixed finite collection of adapted polydiscs
suffices for the Cartesian density bound (4). The fibrewise PSH tests
are just the holomorphic disc tests in the original total space. -/
theorem theorem_2_9_cover (S : Family E X I d) (a : I → ℝ)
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
        (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  refine theorem_2_9_cover_of_slices S ?_ a ha hz μ s P hV U hcov hμ
  intro c hc
  obtain ⟨H, hH, hs⟩ := S.model.uniform_slice_point hc
  refine ⟨H, hH, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hs] with t ht h
  exact fun u hu => h u (hu.model ht)

end UniformSkoda.Snc
