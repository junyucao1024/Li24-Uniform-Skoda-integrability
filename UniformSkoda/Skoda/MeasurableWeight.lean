module

public import UniformSkoda.Skoda.Limit
public import PshLines.LocalPshDiscControl

/-!
# Measurable localization of the extended exponential weight

An upper-semicontinuous potential on a measurable domain gives a globally
measurable exponential weight after extension by zero. This localization
preserves every integral over a subset of the domain, including translated
integrals. Values at poles retain their extended-real meaning throughout.
-/

public section

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace Skoda

section Topological

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Zero extension makes the exponential weight globally measurable without
any hypothesis on the potential outside its domain. -/
theorem measurable_indicator_exponentialWeight {u : X → EReal} {s : Set X}
    (hs : MeasurableSet s) (hu : UpperSemicontinuousOn u s) (α : ℝ) :
    Measurable (s.indicator (fun x => exponentialWeight α (u x))) := by
  classical
  have hsc : UpperSemicontinuousOn (fun x : s => u x) univ :=
    hu.comp continuous_subtypeVal.continuousOn (fun x _ => x.property)
  have hm : Measurable (fun x : s => exponentialWeight α (u x)) :=
    (continuous_exponentialWeight α).measurable.comp
      (upperSemicontinuousOn_univ_iff.mp hsc).measurable
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · convert hm using 1
    funext x
    simp [Set.domRestrict, x.property]
  · have hzero : sᶜ.domRestrict (s.indicator (fun x => exponentialWeight α (u x))) =
        fun _ : (sᶜ : Set X) => (0 : ℝ≥0∞) := by
      funext x
      change s.indicator (fun x => exponentialWeight α (u x)) (x : X) = 0
      exact Set.indicator_of_notMem x.property _
    rw [hzero]
    exact measurable_const

/-- The original weight is measurable with respect to restriction to the
domain; global measurability of the potential is unnecessary. -/
theorem aemeasurable_exponentialWeight_restrict {u : X → EReal} {s : Set X}
    (hs : MeasurableSet s) (hu : UpperSemicontinuousOn u s) (α : ℝ)
    (μ : Measure X) :
    AEMeasurable (fun x => exponentialWeight α (u x)) (μ.restrict s) :=
  (aemeasurable_indicator_iff hs).mp
    (measurable_indicator_exponentialWeight hs hu α).aemeasurable

end Topological

section Integrals

variable {X : Type*} [MeasurableSpace X]

/-- Localization does not change an integral over a measurable subset. -/
theorem lintegral_indicator_exponentialWeight_eq {u : X → EReal}
    {s t : Set X} (ht : MeasurableSet t) (hts : t ⊆ s)
    (α : ℝ) (μ : Measure X) :
    (∫⁻ x in t, s.indicator (fun y => exponentialWeight α (u y)) x ∂μ) =
      ∫⁻ x in t, exponentialWeight α (u x) ∂μ := by
  apply setLIntegral_congr_fun ht
  intro x hx
  exact Set.indicator_of_mem (hts hx) _

/-- The same pointwise localization applies after an arbitrary change of
variables whose range lies in the domain on the integration set. -/
theorem lintegral_comp_indicator_exponentialWeight_eq
    {Y : Type*} {u : Y → EReal} {s : Set Y} {t : Set X}
    (ht : MeasurableSet t) (f : X → Y) (hfs : MapsTo f t s)
    (α : ℝ) (μ : Measure X) :
    (∫⁻ x in t, s.indicator (fun y => exponentialWeight α (u y)) (f x) ∂μ) =
      ∫⁻ x in t, exponentialWeight α (u (f x)) ∂μ := by
  apply setLIntegral_congr_fun ht
  intro x hx
  exact Set.indicator_of_mem (hfs hx) _

end Integrals

section ComplexSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Actual PSH germs supply the upper semicontinuity needed by localization. -/
theorem measurable_indicator_exponentialWeight_of_psh {u : E → EReal} {U : Set E}
    (hu : PshLines.PlurisubharmonicOn u U) (hU : MeasurableSet U) (α : ℝ) :
    Measurable (U.indicator (fun x => exponentialWeight α (u x))) :=
  measurable_indicator_exponentialWeight hU hu.upperSemicontinuousOn α

/-- Open-ball specialization used in the classical local theorem. -/
theorem measurable_ball_indicator_exponentialWeight {u : E → EReal}
    {b : E} {R : ℝ} (hu : PshLines.PlurisubharmonicOn u (ball b R)) (α : ℝ) :
    Measurable ((ball b R).indicator (fun x => exponentialWeight α (u x))) :=
  measurable_indicator_exponentialWeight_of_psh hu measurableSet_ball α

/-- Translation preserves measurability of the localized weight. -/
theorem measurable_translated_indicator_exponentialWeight {u : E → EReal} {U : Set E}
    (hu : PshLines.PlurisubharmonicOn u U) (hU : MeasurableSet U) (α : ℝ) (a : E) :
    Measurable (fun x => U.indicator (fun y => exponentialWeight α (u y)) (a + x)) :=
  (measurable_indicator_exponentialWeight_of_psh hu hU α).comp
    (continuous_const.add continuous_id).measurable

omit [NormedSpace ℂ E] in
/-- The integral of the zero extension agrees on every contained open ball. -/
theorem lintegral_ball_indicator_exponentialWeight_eq {u : E → EReal}
    {U : Set E} {a : E} {r : ℝ} (hBU : ball a r ⊆ U) (α : ℝ) (μ : Measure E) :
    (∫⁻ x in ball a r, U.indicator (fun y => exponentialWeight α (u y)) x ∂μ) =
      ∫⁻ x in ball a r, exponentialWeight α (u x) ∂μ :=
  lintegral_indicator_exponentialWeight_eq measurableSet_ball hBU α μ

omit [NormedSpace ℂ E] in
/-- Translated integration over the centered ball retains the original
weight whenever the translated ball lies in the domain. -/
theorem lintegral_translated_ball_indicator_exponentialWeight_eq {u : E → EReal}
    {U : Set E} {a : E} {r : ℝ} (hBU : ball a r ⊆ U) (α : ℝ) (μ : Measure E) :
    (∫⁻ x in ball 0 r,
      U.indicator (fun y => exponentialWeight α (u y)) (a + x) ∂μ) =
      ∫⁻ x in ball 0 r, exponentialWeight α (u (a + x)) ∂μ := by
  apply lintegral_comp_indicator_exponentialWeight_eq measurableSet_ball (fun x => a + x)
    ?_ α μ
  intro x hx
  apply hBU
  simpa [mem_ball, dist_eq_norm] using hx

end ComplexSpace

end Skoda
