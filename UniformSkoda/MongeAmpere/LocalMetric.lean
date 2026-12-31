module

public import UniformSkoda.MongeAmpere.SmoothVolume
public import UniformSkoda.MongeAmpere.Coordinates

/-!
# Local Kähler potentials and the determinant equation

These lemmas apply to arbitrary Kähler forms given locally by a system
of strictly plurisubharmonic potentials. There is no dependence on
projectivity in the coordinate calculation.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

open ContinuousAlternatingMap

variable {d n : ℕ} {M : Type*} [TopologicalSpace M]
  {j : M → Point d} {e e' : OpenPartialHomeomorph M (Space n)} {u : M → ℝ}
  {U : Set M} {x : M}

variable [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
  {Ω : KahlerForm n M} {φ : M → ℝ}
local notation "χ" => chartAt (Space n)
local notation "Iℝ" => 𝓘(ℝ, Space n)

omit [IsManifold 𝓘(ℂ, Space n) ω M] in
theorem at_center (hu : ContDiffAt ℝ ∞ (u ∘ (χ x).symm) (χ x x)) :
    (hessian (u ∘ (χ x).symm) (χ x x)).PosDef ↔ (mddbar n u x).IsPositive := by
  have hd := hu.of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  rw [hessian_eq hd, isPositive_iff]
  exact ⟨fun h => ⟨isOneOne_ddbar hd, h⟩, fun h => h.2⟩

omit [IsManifold 𝓘(ℂ, Space n) ω M] in
theorem sum_at_center (hφ : ContMDiffAt Iℝ 𝓘(ℝ) ∞ φ x) (hu : ContMDiffAt Iℝ 𝓘(ℝ) ∞ u x) :
    mddbar n (φ + u) x = mddbar n u x + mddbar n φ x := by
  rw [add_comm (mddbar n _ x)]
  change ddbar ((φ ∘ (χ x).symm) + u ∘ (χ x).symm) (χ x x) = _
  exact ddbar_add ((smoothAt_iff.mp hφ).of_le (by simp)) ((smoothAt_iff.mp hu).of_le (by simp))

theorem smooth_in_chart {y : M} (hy : y ∈ (χ x).source) (hu : ContMDiffAt Iℝ 𝓘(ℝ) ∞ u y) :
    ContDiffAt ℝ ∞ (u ∘ (χ x).symm) (χ x y) := by
  have hc : ContMDiffOn Iℝ Iℝ ∞ (χ x).symm (χ x).target := contMDiffOn_chart_symm
  have he := hc.contMDiffAt ((χ x).open_target.mem_nhds ((χ x).map_source hy))
  exact contMDiffAt_iff_contDiffAt.mp
    ((show ContMDiffAt Iℝ 𝓘(ℝ) ∞ u ((χ x).symm (χ x y)) from
      by rwa [(χ x).left_inv hy]).comp _ he)

theorem smooth_of_chart {y : M} (hy : y ∈ (χ x).source)
    (hu : ContDiffAt ℝ ∞ (u ∘ (χ x).symm) (χ x y)) : ContMDiffAt Iℝ 𝓘(ℝ) ∞ u y := by
  have hc : ContMDiffOn Iℝ Iℝ ∞ (χ x) (χ x).source := contMDiffOn_chart
  have he := hc.contMDiffAt ((χ x).open_source.mem_nhds hy)
  refine ((contMDiffAt_iff_contDiffAt.mpr hu).comp _ he).congr_of_eventuallyEq ?_
  filter_upwards [(χ x).eventually_left_inverse hy] with z hz
  exact congrArg u hz.symm

/-- A potential of the metric, fixed on one open subset of a chart. -/
structure LocalMetric (Ω : KahlerForm n M) (x : M) (U : Set M) (u : M → ℝ) : Prop where
  isOpen : IsOpen U
  subset : U ⊆ (χ x).source
  smooth : ∀ y ∈ U, ContMDiffAt Iℝ 𝓘(ℝ) ∞ u y
  eq : ∀ y ∈ U, Ω y = mddbar n u y

namespace LocalMetric

theorem perturb (h : LocalMetric Ω x U u) (hφ : Ω.IsPotential φ) :
    LocalMetric (Ω.perturb φ hφ) x U (φ + u) := by
  refine ⟨h.isOpen, h.subset, fun y hy => (hφ.1 y).add (h.smooth y hy), ?_⟩
  intro y hy
  rw [sum_at_center (hφ.1 y) (h.smooth y hy), KahlerForm.perturb_apply, h.eq y hy]

variable [T2Space M] [CompactSpace M]

theorem hessian_eq_metric (h : LocalMetric Ω x U u) {y : M} (hy : y ∈ U) :
    hessian (u ∘ (χ x).symm) (χ x y) = Ω.metricInChart x (χ x y) := by
  have hs := h.subset hy
  have hd := smooth_in_chart hs (h.smooth y hy)
  have hx := h.isOpen.eventually_mem hy
  obtain ⟨f, hf, he⟩ := extend_smooth_germ (hx.mono fun _ hw => h.smooth _ hw)
  have h1 : Ω.toFormField =ᶠ[𝓝 y] mddbar n f := by
    filter_upwards [hx, he.eventuallyEq_nhds] with w hw hwe
    exact (h.eq w hw).trans (mddbar_congr hwe).symm
  have hz := (χ x).map_source hs
  have h2 := (χ x).symm.continuousAt hz
  rw [hessian_eq (hd.of_le (by simp)), complexHessian, KahlerForm.metricInChart]
  congr 1
  symm
  refine chartRep_of_local (by rw [target_eq]; exact hz) hf ?_ ?_
  · change _ =ᶠ[𝓝 ((χ x).symm (χ x y))] _
    rwa [(χ x).left_inv hs]
  · have ht := h2.tendsto
    rw [(χ x).left_inv hs] at ht
    exact he.comp_tendsto ht

theorem positive (h : LocalMetric Ω x U u) : PositiveIn (χ x) U u := by
  intro y hy
  refine ⟨smooth_in_chart (h.subset hy) (h.smooth y hy), ?_⟩
  rw [h.hessian_eq_metric hy]
  exact Ω.posDef_metricInChart x (by rw [target_eq]; exact (χ x).map_source (h.subset hy))

theorem equation [MeasurableSpace M] [BorelSpace M] (h : LocalMetric Ω x U u) :
    EquationIn (χ x) U u Ω.volume := by
  intro S hs hS
  have hi := hS.trans h.subset
  rw [volume_inChart Ω x S hs hi]
  apply setLIntegral_congr_fun (chart_image_measurable _ hs hi)
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  rw [h.hessian_eq_metric (hS hy)]
  rfl

end LocalMetric
end UniformSkoda.MongeAmpere
