module

public import UniformSkoda.LogDomain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
# The angular probability measure and complex lines in log coordinates

The phase torus is the product of additive circles of period `2π`.
We identify its probability integral with the integral on the full
angle box divided by `(2π)^p`. Varying the imaginary part of a complex
line in the logarithms simply translates the phase torus.
-/

public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace UniformSkoda.Torus

scoped instance periodPositive : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The angular variables modulo their common period. -/
abbrev Phase (p : ℕ) := Fin p → AddCircle (2 * Real.pi)

/-- Probability measure on the phase torus. -/
@[expose] def angular (p : ℕ) : Measure (Phase p) :=
  (ENNReal.ofReal (2 * Real.pi) ^ p)⁻¹ • volume

instance angular_prob (p : ℕ) : IsProbabilityMeasure (angular p) := by
  constructor
  rw [angular, smul_apply, volume_pi, Measure.pi_univ]
  simp only [AddCircle.measure_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

variable {p q : ℕ}

/-- The half-open box of real angles, one period in each coordinate. -/
@[expose] def angleBox (p : ℕ) : Set (Fin p → ℝ) :=
  univ.pi (fun _ => Ioc 0 (2 * Real.pi))

/-- Reduce each real angle modulo `2π`. -/
@[expose] def wrap (θ : Fin p → ℝ) : Phase p := fun i => θ i

theorem measurePreserving_wrap (p : ℕ) :
    MeasurePreserving (wrap (p := p)) (volume.restrict (angleBox p)) volume := by
  rw [angleBox, volume_pi, Measure.restrict_pi_pi, volume_pi]
  exact measurePreserving_pi _ _ fun _ => by
    simpa only [zero_add] using AddCircle.measurePreserving_mk (2 * Real.pi) 0

/-- In real angular coordinates the density is `(2π)⁻ᵖ`. -/
theorem angular_integral {f : Phase p → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂angular p =
      (ENNReal.ofReal (2 * Real.pi) ^ p)⁻¹ * ∫⁻ θ in angleBox p, f (wrap θ) := by
  rw [angular, lintegral_smul_measure, (measurePreserving_wrap p).lintegral_comp hf, smul_eq_mul]

/-- Translation invariance requires no integrability of the integrand. -/
theorem angular_translate (f : Phase p → ℝ≥0∞) (b : Phase p) :
    ∫⁻ a, f (b + a) ∂angular p = ∫⁻ a, f a ∂angular p := by
  rw [angular, lintegral_smul_measure, lintegral_smul_measure, lintegral_add_left_eq_self]

/-- The point whose first coordinates have log moduli `x` and phases
`a`, with transverse coordinates `w`. -/
@[expose] def point (x : Fin p → ℝ) (w : Fin q → ℂ) (a : Phase p) : LogSpace p q :=
  (fun i => Complex.exp (x i) * ((a i).toCircle : ℂ), w)

private theorem toCircle_wrap (θ : ℝ) :
    (AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, div_self (by positivity), one_mul, Circle.coe_exp]

theorem point_wrap (x θ : Fin p → ℝ) (w : Fin q → ℂ) :
    point x w (wrap θ) =
      (fun i => Complex.exp ((x i : ℂ) + (θ i : ℂ) * Complex.I), w) := by
  exact Prod.ext (funext fun i => by simp only [point, wrap, toCircle_wrap, Complex.exp_add]) rfl

theorem norm_point (x : Fin p → ℝ) (w : Fin q → ℂ) (a : Phase p) (i : Fin p) :
    ‖(point x w a).1 i‖ = Real.exp (x i) := by
  simp [point, Complex.norm_exp]

/-- The affine segment in the real logarithms, extended to all real
parameters. -/
@[expose] def mix (x y : Fin p → ℝ) (t : ℝ) : Fin p → ℝ := (1 - t) • x + t • y

@[simp] theorem mix_zero (x y : Fin p → ℝ) : mix x y 0 = x := by simp [mix]
@[simp] theorem mix_one (x y : Fin p → ℝ) : mix x y 1 = y := by simp [mix]

/-- Complexification of a real line segment in the logarithms. -/
@[expose] def line (x y : Fin p → ℝ) (w : Fin q → ℂ) (z : ℂ) (a : Phase p) :
    LogSpace p q :=
  (fun i => Complex.exp ((1 - z) * (x i : ℂ) + z * (y i : ℂ)) * ((a i).toCircle : ℂ), w)

theorem line_eq (x y : Fin p → ℝ) (w : Fin q → ℂ) (z : ℂ) (a : Phase p) :
    line x y w z a = point (mix x y z.re) w
      (wrap (fun i => z.im * (y i - x i)) + a) := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [line, point, Pi.add_apply, AddCircle.toCircle_add, Circle.coe_mul, wrap,
    toCircle_wrap, ← mul_assoc, ← Complex.exp_add]
  have h : (1 - z) * (x i : ℂ) + z * (y i : ℂ) =
      (mix x y z.re i : ℂ) + ((z.im * (y i - x i) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [mix, Complex.mul_re, Complex.mul_im]
    ring
  rw [h]

theorem differentiable_line (x y : Fin p → ℝ) (w : Fin q → ℂ) (a : Phase p) :
    Differentiable ℂ (fun z => line x y w z a) := by
  unfold line
  fun_prop

private theorem continuous_phase (i : Fin p) :
    Continuous (fun a : Phase p => ((a i).toCircle : ℂ)) :=
  continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp (continuous_apply i))

theorem continuous_line (x y : Fin p → ℝ) (w : Fin q → ℂ) :
    Continuous (Function.uncurry (line x y w)) := by
  exact (continuous_pi fun i => (show Continuous
    (fun z : ℂ => Complex.exp ((1 - z) * (x i : ℂ) + z * (y i : ℂ))) by fun_prop).comp
      continuous_fst |>.mul ((continuous_phase i).comp continuous_snd)).prodMk continuous_const

theorem continuous_point (x : Fin p → ℝ) (w : Fin q → ℂ) :
    Continuous (point x w) :=
  (continuous_pi fun i => continuous_const.mul (continuous_phase i)).prodMk continuous_const

end UniformSkoda.Torus
