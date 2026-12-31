module

public import UniformSkoda.MongeAmpere.SmoothVolume

/-!
# Pointwise identification of the metric determinant

The measure in (2) is originally characterized by integrals on Borel
sets. On each graph the coordinate densities are continuous. Thus the
determinant equality holds everywhere, including the centre of the
chart where the Ricci form is computed.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace UniformSkoda.MongeAmpere

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
  {e : OpenPartialHomeomorph M (Space n)} {μ : Measure M} {f g : Space n → ℝ}

theorem InChart.smul (h : InChart e μ f) {c : ℝ} (hc : 0 ≤ c) :
    InChart e (ENNReal.ofReal c • μ) (fun z => c * f z) := by
  intro S hs hS
  simp only [smul_apply, smul_eq_mul, h S hs hS, ENNReal.ofReal_mul hc,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem InChart.congr [BorelSpace M] (hf : InChart e μ f) (he : EqOn f g e.target) : InChart e μ g := by
  intro S hs hS
  rw [hf S hs hS]
  apply setLIntegral_congr_fun₀
  · exact (chart_image_measurable e hs hS).nullMeasurableSet
  exact fun _ hz => congrArg ENNReal.ofReal (he ((e.mapsTo.mono_left hS).image_subset hz))

theorem InChart.eqOn [BorelSpace M] (hf : InChart e μ f) (hg : InChart e μ g)
    (hfc : ContinuousOn f e.target) (hgc : ContinuousOn g e.target)
    (hfp : ∀ z ∈ e.target, 0 < f z) (hgp : ∀ z ∈ e.target, 0 < g z) :
    EqOn f g e.target := by
  have hs := e.open_source.measurableSet
  have he := (hf.map_eq hs Subset.rfl).symm.trans (hg.map_eq hs Subset.rfl)
  rw [e.image_source_eq_target] at he
  have hfc' := ENNReal.continuous_ofReal.comp_continuousOn hfc
  have hgc' := ENNReal.continuous_ofReal.comp_continuousOn hgc
  have hm := e.open_target.measurableSet
  have ha := (withDensity_eq_iff_of_sigmaFinite (hfc'.aemeasurable hm)
    (hgc'.aemeasurable hm)).mp he
  intro z hz
  exact (ENNReal.ofReal_eq_ofReal_iff (hfp _ hz).le (hgp _ hz).le).mp
    (Measure.eqOn_open_of_ae_eq ha e.open_target hfc' hgc' hz)

end UniformSkoda.MongeAmpere
