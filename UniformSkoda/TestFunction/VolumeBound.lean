module

public import UniformSkoda.TestFunction.VolumeBoundLocal
import UniformSkoda.Strata

/-!
# Uniform bounds for the background volume of nearby fibres

Li §2.3. Compactness of the central fibre gives a fixed finite list
of coordinate bounds. Properness keeps the same charts valid on all
sufficiently small nonzero fibres. No closedness condition on the
background form is needed for this estimate.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family.AmbientMetric

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    [MeasurableSpace X] (G : S.AmbientMetric)

/-- Uniform over the parameter and over any measure satisfying the
chart formulas of the fixed ambient metric. -/
theorem exists_measure_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ μ : Measure X, G.IsVolumeAt t μ →
      μ univ ≤ ENNReal.ofReal M := by
  let U := fun P : S.Polydisc => P.map '' ball 0 1
  have ho (P : S.Polydisc) : IsOpen (U P) :=
    P.map.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans P.source)
  have hc : S.model.fibre 0 ⊆ ⋃ P, U P := by
    intro x hx
    obtain ⟨P, _, rfl⟩ := S.exists_framed hx
    exact mem_iUnion.mpr ⟨P, mem_image_of_mem _ (mem_ball_self zero_lt_one)⟩
  obtain ⟨s, hs⟩ := S.model.isCompact_central.elim_finite_subcover U ho hc
  have hcov := S.model.eventually_subset_of_central
    (isOpen_iUnion fun P => isOpen_iUnion fun _ => ho P) hs
  choose B hB hb using fun P => G.exists_chart_volume_bound P
  let C := ∑ P ∈ s, B P
  have hC : C < ⊤ := ENNReal.sum_lt_top.mpr fun P _ => hB P
  refine ⟨C.toReal + 1, by positivity, ?_⟩
  filter_upwards [hcov.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hst ht
  intro μ hμ
  have hsub : S.fibre t ⊆ ⋃ P ∈ s, S.fibre t ∩ U P := by
    rw [← inter_iUnion₂]
    exact subset_inter (Subset.refl _) hst
  calc
    μ univ = μ (S.fibre t) := by
      rw [← Measure.restrict_apply_univ (S.fibre t), hμ.restrict_fibre]
    _ ≤ μ (⋃ P ∈ s, S.fibre t ∩ U P) := measure_mono hsub
    _ ≤ ∑ P ∈ s, μ (S.fibre t ∩ U P) := measure_biUnion_finset_le _ _
    _ ≤ C := Finset.sum_le_sum fun P _ => hb P t ht μ hμ
    _ = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC.ne).symm
    _ ≤ ENNReal.ofReal (C.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)

variable [BorelSpace X]

/-- The unscaled top wedge has uniformly bounded fibre mass. -/
theorem exists_volume_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), G.volume t univ ≤ ENNReal.ofReal M := by
  obtain ⟨M, hM, hb⟩ := G.exists_measure_bound
  refine ⟨M, hM, ?_⟩
  filter_upwards [hb, G.eventually_isVolumeAt] with t ht hμ
  exact ht _ hμ

/-- A single transverse ball gives a uniform positive lower bound
when the central fibre is nonempty. -/
theorem exists_volume_lower_bound (hne : (S.fibre 0).Nonempty) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ENNReal.ofReal m ≤ G.volume t univ := by
  obtain ⟨x, hx, _⟩ := S.model.regular_meets isOpen_univ (by rw [inter_univ]; exact hne)
  obtain ⟨_, ⟨P, V, hV, hm, rfl⟩, _, hp⟩ := S.model.regular_chart hx
  obtain ⟨m, hm', hb⟩ := G.positiveRegularVolume.patch_lower_bound P ⟨V, hV, hm⟩ hp
  exact ⟨m, hm', hb.mono fun _ h => h.trans (measure_mono (subset_univ _))⟩

theorem exists_volume_bounds (hne : (S.fibre 0).Nonempty) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal m ≤ G.volume t univ ∧ G.volume t univ ≤ ENNReal.ofReal M := by
  obtain ⟨m, hm, hl⟩ := G.exists_volume_lower_bound hne
  obtain ⟨M, hM, hu⟩ := G.exists_volume_bound
  exact ⟨m, M, hm, hM, hl.and hu⟩

end UniformSkoda.Snc.Family.AmbientMetric
