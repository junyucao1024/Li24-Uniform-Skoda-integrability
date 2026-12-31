module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The exponential estimate for averages of potential kernels

Jensen's inequality moves the exponential inside a probability average, and
Tonelli changes the order of integration. Consequently a uniform spatial
integral bound for the exponential kernel bounds the exponential of its
average. The hypotheses concern the kernel, not the exponential potential
that is the conclusion.

The nonnegative-kernel version also derives almost-everywhere integrability
of the kernel slices from the spatial kernel bound. It therefore does not
silently use the Bochner integral's zero value on a nonintegrable slice.
These are measure-theoretic ingredients for logarithmic potentials; the
subharmonic representation and its mass bound are separate obligations.
-/

public section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace UniformSkodaSkoda

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]

/-- Probability Jensen for the exponential, with a nonnegative extended-real
integral on the right. Both Bochner integrals used in the proof are genuine. -/
theorem exp_integral_le_lintegral_exp {f : Y → ℝ}
    (hf : Integrable f ν) (he : Integrable (fun y => Real.exp (f y)) ν) :
    ENNReal.ofReal (Real.exp (∫ y, f y ∂ν)) ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (f y)) ∂ν := by
  have hj : Real.exp (∫ y, f y ∂ν) ≤ ∫ y, Real.exp (f y) ∂ν :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall (fun _ => mem_univ _)) hf he
  exact (ENNReal.ofReal_le_ofReal hj).trans_eq
    (ofReal_integral_eq_lintegral_ofReal he
      (Filter.Eventually.of_forall (fun y => (Real.exp_pos (f y)).le)))

/-- Integrated Jensen--Tonelli. Integrability is needed only for almost every
potential slice; the exponential kernel need only be jointly measurable. -/
theorem lintegral_exp_integral_le [SFinite μ] {F : X → Y → ℝ}
    (hF : Measurable (Function.uncurry F))
    (hfi : ∀ᵐ x ∂μ, Integrable (F x) ν)
    (hei : ∀ᵐ x ∂μ, Integrable (fun y => Real.exp (F x y)) ν) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (∫ y, F x y ∂ν)) ∂μ) ≤
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (Real.exp (F x y)) ∂μ ∂ν := by
  have hm : Measurable (Function.uncurry
      (fun x y => ENNReal.ofReal (Real.exp (F x y)))) := by
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hF)
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (F x y)) ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hfi, hei] with x hx he
      exact exp_integral_le_lintegral_exp hx he
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

/-- A uniform bound on each spatial kernel integral gives a bound on the
double integral, using only Tonelli and the probability normalization. -/
theorem lintegral_exp_kernel_le [SFinite μ] {F : X → Y → ℝ}
    (hF : Measurable (Function.uncurry F)) {K : ℝ≥0∞}
    (hK : ∀ᵐ y ∂ν, (∫⁻ x, ENNReal.ofReal (Real.exp (F x y)) ∂μ) ≤ K) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (F x y)) ∂ν ∂μ) ≤ K := by
  have hm : Measurable (Function.uncurry
      (fun x y => ENNReal.ofReal (Real.exp (F x y)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hF)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _y, K ∂ν := lintegral_mono_ae hK
    _ = K := by simp

/-- Spatial integrability of the exponential kernel supplies almost-everywhere
integrability of both the exponential slices and a nonnegative kernel itself. -/
theorem ae_integrable_kernel_of_exp_bound [SFinite μ] {F : X → Y → ℝ}
    (hF : Measurable (Function.uncurry F)) (hpos : ∀ x y, 0 ≤ F x y)
    {K : ℝ≥0∞} (hfin : K < ⊤)
    (hK : ∀ᵐ y ∂ν, (∫⁻ x, ENNReal.ofReal (Real.exp (F x y)) ∂μ) ≤ K) :
    ∀ᵐ x ∂μ, Integrable (F x) ν ∧
      Integrable (fun y => Real.exp (F x y)) ν := by
  have hm : Measurable (Function.uncurry
      (fun x y => ENNReal.ofReal (Real.exp (F x y)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hF)
  have htotal := (lintegral_exp_kernel_le hF hK).trans_lt hfin
  have hae := ae_lt_top hm.lintegral_prod_right htotal.ne
  filter_upwards [hae] with x hx
  have hexp : Integrable (fun y => Real.exp (F x y)) ν :=
    (lintegral_ofReal_ne_top_iff_integrable
      (Real.continuous_exp.measurable.comp hF.of_uncurry_left).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => (Real.exp_pos (F x y)).le))).mp hx.ne
  refine ⟨hexp.mono_nonneg hF.of_uncurry_left.aestronglyMeasurable
    (Filter.Eventually.of_forall (hpos x)) ?_, hexp⟩
  exact Filter.Eventually.of_forall fun y => by
    have h := Real.add_one_le_exp (F x y)
    linarith

/-- The exponential potential is bounded by the spatial exponential-kernel
bound. In particular, finiteness is proved, rather than supplied as a hypothesis
about the potential. The first conclusion records genuine slice integrability. -/
theorem exponential_potential_bound [SFinite μ] {F : X → Y → ℝ}
    (hF : Measurable (Function.uncurry F)) (hpos : ∀ x y, 0 ≤ F x y)
    {K : ℝ≥0∞} (hfin : K < ⊤)
    (hK : ∀ᵐ y ∂ν, (∫⁻ x, ENNReal.ofReal (Real.exp (F x y)) ∂μ) ≤ K) :
    (∀ᵐ x ∂μ, Integrable (F x) ν) ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (∫ y, F x y ∂ν)) ∂μ) ≤ K := by
  have hi := ae_integrable_kernel_of_exp_bound hF hpos hfin hK
  refine ⟨hi.mono (fun _ hx => hx.1), ?_⟩
  calc
    _ ≤ ∫⁻ y, ∫⁻ x, ENNReal.ofReal (Real.exp (F x y)) ∂μ ∂ν :=
      lintegral_exp_integral_le hF (hi.mono (fun _ hx => hx.1))
        (hi.mono (fun _ hx => hx.2))
    _ ≤ ∫⁻ _y, K ∂ν := lintegral_mono_ae hK
    _ = K := by simp

/-- A fixed additive remainder only multiplies the exponential bound by its
exponential. This is the form used after a lower estimate for the harmonic
part of a subharmonic function's logarithmic-potential representation. -/
theorem exponential_bound_of_potential_majorant [SFinite μ] {F : X → Y → ℝ}
    (hF : Measurable (Function.uncurry F)) (hpos : ∀ x y, 0 ≤ F x y)
    {K : ℝ≥0∞} (hfin : K < ⊤)
    (hK : ∀ᵐ y ∂ν, (∫⁻ x, ENNReal.ofReal (Real.exp (F x y)) ∂μ) ≤ K)
    {g : X → ℝ} {A : ℝ}
    (hg : ∀ᵐ x ∂μ, g x ≤ A + ∫ y, F x y ∂ν) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ) ≤
      ENNReal.ofReal (Real.exp A) * K := by
  have hbound := (exponential_potential_bound hF hpos hfin hK).2
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (A + ∫ y, F x y ∂ν)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hg] with x hx
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)
    _ = ENNReal.ofReal (Real.exp A) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (∫ y, F x y ∂ν)) ∂μ := by
      simp_rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos A).le]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right hbound _

/-- The previous conclusion is a genuine integrability statement whenever
the represented function is measurable. -/
theorem integrable_exp_of_potential_majorant [SFinite μ] {F : X → Y → ℝ}
    (hF : Measurable (Function.uncurry F)) (hpos : ∀ x y, 0 ≤ F x y)
    {K : ℝ≥0∞} (hfin : K < ⊤)
    (hK : ∀ᵐ y ∂ν, (∫⁻ x, ENNReal.ofReal (Real.exp (F x y)) ∂μ) ≤ K)
    {g : X → ℝ} (hgm : Measurable g) {A : ℝ}
    (hg : ∀ᵐ x ∂μ, g x ≤ A + ∫ y, F x y ∂ν) :
    Integrable (fun x => Real.exp (g x)) μ := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (Real.continuous_exp.measurable.comp hgm).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos (g x)).le))).mp
  exact ((exponential_bound_of_potential_majorant hF hpos hfin hK hg).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)).ne

end UniformSkodaSkoda
