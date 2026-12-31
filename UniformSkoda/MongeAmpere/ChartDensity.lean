module

public import UniformSkoda.MongeAmpere.Glue
public import UniformSkoda.MongeAmpere.Local

/-!
# Ratios of two chart densities

The chart need not be measurable off its source. Every pushforward
uses a restriction to a Borel subset of that source.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace UniformSkoda.MongeAmpere

variable {M E : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace E]

section
variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_inter_preimage {e : M → E} {U : Set M} (he : ContinuousOn e U)
    (hu : MeasurableSet U) {V : Set E} (hv : MeasurableSet V) : MeasurableSet (U ∩ e ⁻¹' V) := by
  have h := hu.subtype_image (hv.preimage he.domRestrict.measurable)
  convert h using 1
  ext x
  exact ⟨fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩⟩

theorem chart_image_measurable (e : OpenPartialHomeomorph M E) {S : Set M}
    (hs : MeasurableSet S) (hS : S ⊆ e.source) : MeasurableSet (e '' S) := by
  rw [e.image_eq_target_inter_inv_preimage hS]
  exact measurable_inter_preimage e.symm.continuousOn e.open_target.measurableSet hs

end

variable [MeasureSpace E] [BorelSpace E]

/-- Lebesgue density of a measure in the chart `e`. -/
@[expose] def InChart (e : OpenPartialHomeomorph M E) (μ : Measure M) (f : E → ℝ) : Prop :=
  ∀ S : Set M, MeasurableSet S → S ⊆ e.source →
    μ S = ∫⁻ z in e '' S, ENNReal.ofReal (f z)

variable {e : OpenPartialHomeomorph M E} {μ ν : Measure M} {f g : E → ℝ}

theorem InChart.map_eq (h : InChart e ν g) {S : Set M} (hs : MeasurableSet S)
    (hS : S ⊆ e.source) :
    (ν.restrict S).map e = (volume.restrict (e '' S)).withDensity (fun z => ENNReal.ofReal (g z)) := by
  ext T hT
  have hc := e.continuousOn.mono hS
  rw [Measure.map_apply_of_aemeasurable (hc.aemeasurable hs) hT, Measure.restrict_apply' hs,
    inter_comm, h _ (measurable_inter_preimage hc hs hT) (inter_subset_left.trans hS),
    image_inter_preimage, withDensity_apply _ hT, Measure.restrict_restrict hT, inter_comm T]

theorem InChart.ratio (hf : InChart e μ f) (hg : InChart e ν g)
    (hfc : ContinuousOn f e.target) (hgc : ContinuousOn g e.target)
    (hfp : ∀ z ∈ e.target, 0 < f z) (hgp : ∀ z ∈ e.target, 0 < g z) :
    DensityOn μ ν e.source ((f / g) ∘ e) := by
  have hρ := hfc.div hgc (fun z hz => (hgp z hz).ne')
  refine ⟨e.open_source, hρ.comp e.continuousOn e.mapsTo,
    fun x hx => div_pos (hfp _ (e.map_source hx)) (hgp _ (e.map_source hx)), ?_⟩
  apply restrict_eq_of_measurable e.open_source.measurableSet
  intro S hs hS
  have hT := chart_image_measurable e hs hS
  have hi : e '' S ⊆ e.target := (e.mapsTo.mono_left hS).image_subset
  let r : E → ℝ≥0∞ := fun z => ENNReal.ofReal ((f / g) z)
  have hr : AEMeasurable r (volume.restrict (e '' S)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hρ.mono hi)).aemeasurable hT
  have hr' : AEMeasurable r ((ν.restrict S).map e) := by
    rw [hg.map_eq hs hS]
    exact hr.mono_ac (withDensity_absolutelyContinuous _ _)
  have hd : AEMeasurable (fun z => ENNReal.ofReal (g z)) (volume.restrict (e '' S)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hgc.mono hi)).aemeasurable hT
  rw [hf S hs hS, withDensity_apply _ hs]
  change _ = ∫⁻ x in S, r (e x) ∂ν
  rw [← lintegral_map' hr' ((e.continuousOn.mono hS).aemeasurable hs), hg.map_eq hs hS,
    lintegral_withDensity_eq_lintegral_mul₀ hd hr]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hT] with z hz
  have hp := hgp z (hi hz)
  change ENNReal.ofReal (f z) = ENNReal.ofReal (g z) * ENNReal.ofReal (f z / g z)
  rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']

end UniformSkoda.MongeAmpere
