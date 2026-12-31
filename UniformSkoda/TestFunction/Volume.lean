module

public import UniformSkoda.TestFunction.VolumeRegular
public import Mathlib.MeasureTheory.Measure.Support
import UniformSkoda.Strata

/-!
# The Hermitian volume of the nearby fibres

Li §2.1. A fixed compatible positive Hermitian metric determines a
finite measure on every compact nonzero fibre covered by the adapted
charts. For all sufficiently small nonzero parameters this condition
holds and the support equals the entire fibre. The coordinate formula
on one-branch charts supplies the positivity input for the adjacent
component argument.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family.AmbientMetric

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    [MeasurableSpace X]

/-- Positive local densities give full topological support. -/
theorem IsVolumeAt.support_eq {G : S.AmbientMetric} {t : ℂ} {μ : Measure X}
    (hμ : G.IsVolumeAt t μ) (ha : VolumeChart.Atlas (S.fibre t) (G.volumeCharts t)) :
    μ.support = S.fibre t := by
  refine Subset.antisymm
    (Measure.support_subset_of_isClosed (isClosed_singleton.preimage S.continuous)
      hμ.support) ?_
  intro x hx
  obtain ⟨c, hc, z, hz, rfl⟩ := ha.cover x hx
  rw [Measure.support_eq_forall_isOpen]
  intro W hW ho
  let V := c.U ∩ c.map ⁻¹' W
  have hv : IsOpen V := c.continuous.isOpen_inter_preimage c.isOpen ho
  have hs : V ⊆ c.U := inter_subset_left
  refine lt_of_lt_of_le (b := μ (c.map '' V)) ?_
    (measure_mono (image_subset_iff.mpr inter_subset_right))
  rw [VolumeChart.IsVolume.measure_image hμ hc hv.measurableSet hs]
  refine pos_iff_ne_zero.mpr fun he => ?_
  have hd := c.density_aemeasurable.mono_measure (Measure.restrict_mono hs le_rfl)
  have hn := (lintegral_eq_zero_iff' hd).mp he
  obtain ⟨w, hw, hw'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hv.measure_pos volume ⟨z, hz, hW⟩).ne' hn
  exact (c.density_pos (hs hw)).ne' hw'

variable [BorelSpace X] (G : S.AmbientMetric)

/-- The actual fibre volume. Set to zero off the compact covered
nonzero fibres, where the local hypotheses need not control the family. -/
@[expose] def volume (t : ℂ) : Measure X := by
  classical
  exact if h : t ≠ 0 ∧ IsCompact (S.fibre t) ∧
      VolumeChart.Atlas (S.fibre t) (G.volumeCharts t) then
    (h.2.2.existsUnique_volume h.2.1).choose
  else 0

theorem isVolumeAt_volume {t : ℂ} (ht : t ≠ 0) (hc : IsCompact (S.fibre t))
    (ha : VolumeChart.Atlas (S.fibre t) (G.volumeCharts t)) : G.IsVolumeAt t (G.volume t) := by
  classical
  rw [volume, dite_eq_left ⟨ht, hc, ha⟩]
  exact (ha.existsUnique_volume hc).choose_spec.1

theorem volume_finite (t : ℂ) : IsFiniteMeasure (G.volume t) := by
  classical
  by_cases h : t ≠ 0 ∧ IsCompact (S.fibre t) ∧
      VolumeChart.Atlas (S.fibre t) (G.volumeCharts t)
  · exact ⟨(G.isVolumeAt_volume h.1 h.2.1 h.2.2).mass_lt_top h.2.2 h.2.1⟩
  · rw [volume, dite_eq_right h]
    infer_instance

theorem eventually_isVolumeAt :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), G.IsVolumeAt t (G.volume t) := by
  filter_upwards [self_mem_nhdsWithin, S.model.eventually_isCompact_fibre,
    G.eventually_volumeAtlas] with t ht hc ha
  exact G.isVolumeAt_volume ht hc ha

theorem eventually_support_eq :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), (G.volume t).support = S.fibre t := by
  filter_upwards [G.eventually_isVolumeAt, G.eventually_volumeAtlas] with t hμ ha
  exact hμ.support_eq ha

theorem eventually_mass (hne : (S.fibre 0).Nonempty) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), 0 < G.volume t univ ∧ G.volume t univ < ⊤ := by
  have hm := S.model.eventually_meets isOpen_univ (by rw [inter_univ]; exact hne)
  filter_upwards [G.eventually_isVolumeAt, G.eventually_volumeAtlas,
    S.model.eventually_isCompact_fibre, hm] with t hμ ha hc ht
  exact hμ.mass ha hc (ht.mono inter_subset_left)

/-- One punctured neighbourhood works simultaneously for every
one-branch chart. The density uses the original metric matrix. -/
theorem eventually_restrict_regular :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ P : S.Polydisc, P.p = 0 →
      (G.volume t).restrict (S.fibre t ∩ P.small) =
        P.regularMeasure (P.transverseDensity ∘ G.gram P) t := by
  filter_upwards [G.eventually_isVolumeAt, self_mem_nhdsWithin] with t hμ ht
  exact fun P hp => hμ.restrict_regular P hp ht

theorem positiveHermitianVolume : S.PositiveHermitianVolume G.volume := by
  intro P _ hp
  exact ⟨G.gram P, G.continuous P, G.positive P,
    G.eventually_restrict_regular.mono fun _ h => h P hp⟩

theorem positiveRegularVolume : S.PositiveRegularVolume G.volume :=
  G.positiveHermitianVolume.positiveRegularVolume

/-- Existence from compatible matrices alone, with the full graph
formulas and the support statement on the nearby fibres. -/
theorem exists_volume :
    ∃ μ : ℂ → Measure X, S.PositiveHermitianVolume μ ∧ (∀ t, IsFiniteMeasure (μ t)) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), G.IsVolumeAt t (μ t) ∧ (μ t).support = S.fibre t :=
  ⟨G.volume, G.positiveHermitianVolume, G.volume_finite,
    G.eventually_isVolumeAt.and G.eventually_support_eq⟩

end UniformSkoda.Snc.Family.AmbientMetric
