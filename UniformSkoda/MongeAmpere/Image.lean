module

public import UniformSkoda.MongeAmpere.Equations
public import UniformSkoda.MongeAmpere.Uniform
public import UniformSkoda.MongeAmpere.Projective

/-!
# Application on a compact connected projective image

Pull a probability supported on the projective locus to its subtype
and transfer the integral back through the measurable embedding.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

open Topology

theorem projective_uniform (n : ℕ) {α B : ℝ} (hα : 0 < α) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d m : ℕ} {t : ℂ} {K : Set (Point d)} {μ : Measure (Point d)},
      IsCompact K → IsConnected K → IsProbabilityMeasure μ → μ Kᶜ = 0 → Regular n K μ →
      0 < m → 0 < logLength t →
      (∀ u, Normalized K m t u →
        (∫⁻ x in K, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal B) →
      ∃ ρ : Measure K, IsProbabilityMeasure ρ ∧ ρ.map Subtype.val = μ ∧
        CalabiYauBound n Subtype.val m t ρ C := by
  obtain ⟨C, hC, hb⟩ := uniform.{0} n hα hB
  refine ⟨C, hC, ?_⟩
  intro d m t K μ hK hc hμ hs hag hm hl hi
  let j : K → Point d := Subtype.val
  have hj : IsEmbedding j := .subtypeVal
  have hmj : MeasurableEmbedding j := .subtypeVal hK.isClosed.measurableSet
  have heq : (μ.comap j).map j = μ := by
    rw [hmj.map_comap, show range j = K from Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)
  have : IsProbabilityMeasure ((μ.comap j).map j) := heq.symm ▸ hμ
  have hρ : IsProbabilityMeasure (μ.comap j) :=
    Measure.isProbabilityMeasure_of_map hmj.measurable.aemeasurable
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hc
  have ha := hag j hj Subtype.range_coe _ heq
  exact ⟨μ.comap j, hρ, heq, hb ha hj.continuous hm hl fun _ ha' hΩ =>
    projective_skoda hj hmj Subtype.range_coe heq hs ha' hΩ hi⟩

end UniformSkoda.MongeAmpere
