module

public import UniformSkoda.Snc.Potential

/-!
# Li's Theorem 2.9 from ordinary simple normal crossings data

Start from the original map with a reduced SNC central fibre and fixed
local potentials. Hypothesis (4) is the Cartesian bound in any normalized
adapted polydisc. The normalization exponent uses nonempty intersections
of the original zero-weight components. The solution constructs the unit
atlas and transports holomorphic disc tests from the given fibre.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ}

theorem Family.Polydisc.weights_eq [Nonempty I] {S : Family E X I d} (P : S.Polydisc)
    {V : Frame X} (hV : V ∈ S.frames) (hm : MapsTo P.map (closedBall 0 1) V.domain)
    (a : I → ℝ) : S.components.weights a (P.toChart V hm) = a ∘ P.label := by
  funext j
  rw [Model.Components.weights, P.label_eq hV hm]
  rfl

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [Fintype I]

/-- Theorem 2.9 for a proper family given locally by a holomorphic unit
times a product of distinct coordinate factors. The input is the bound
(4) in the original Cartesian coordinates and a holomorphic disc test for
the singular potentials. -/
theorem theorem_2_9 (S : Family E X I d) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) (μ : ℂ → Measure X)
    (hμ : ∀ P : S.Polydisc, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in S.fibre t ∩ P.core, f x ∂μ t) ≤
          ENNReal.ofReal (C / logLength t ^ S.exponent a) *
            ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ cartesianFibre (t / P.a) z ∈ P.coreDomain},
              independentWeight (t / P.a) (a ∘ P.label) z * polarDensity z *
                f (P.map (cartesianFibre (t / P.a) z))) :
    ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ u : X → EReal, S.Normalized t u →
        (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  have : Nonempty I := ⟨hz.choose⟩
  obtain ⟨δ, α, A, hδ, hα, hA, h⟩ := UniformSkoda.theorem_2_9 S.components a ha hz μ (by
    rintro _ ⟨P, V, hV, hm, rfl⟩
    rw [P.weights_eq hV hm, S.exponent_eq]
    exact hμ P)
  exact ⟨δ, α, A, hδ, hα, hA, fun t ht hlt u hu => h t ht hlt u (hu.model (norm_pos_iff.mp ht))⟩

end UniformSkoda.Snc
