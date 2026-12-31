module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# A smooth profile for the test function in Li, Lemma 2.1

Write `T = -log |t|` and `b = log δ`. To dominate the two terms in
the logarithmic derivative inequality in Lemma 2.1, integrate their
sum in the exponent of the speed `|Φ'|`. Multiply by the flat cutoff
`expNegInvGlue (b - x)`. Its derivative contributes another nonnegative
term to `Φ''`, including at the cutoff. The resulting single formula
works on the whole real line.
-/

public section
noncomputable section

open Real Set

namespace UniformSkoda.TestFunction.Profile

/-- The scale required in the differential inequality in Lemma 2.1. -/
@[expose] def scale (n : ℕ) (T x : ℝ) : ℝ :=
  max (exp x) (exp ((-2 * T - x) / n))

/-- The normalization depends only on the fixed geometric bounds. -/
@[expose] def amplitude (n : ℕ) (C D : ℝ) : ℝ :=
  exp (-(C * ((n : ℝ) * exp (D / n)))) / 3

/-- A primitive of minus the sum of the two exponential weights. -/
@[expose] def phase (n : ℕ) (C T x : ℝ) : ℝ :=
  C * ((n : ℝ) * exp ((-2 * T - x) / n) - exp x)

/-- The nonnegative speed of the profile. -/
@[expose] def speed (n : ℕ) (C D b T x : ℝ) : ℝ :=
  amplitude n C D * exp (phase n C T x) * expNegInvGlue (b - x)

/-- The scalar profile `Φ`, to be evaluated at `x = log h`. -/
@[expose] def phi (n : ℕ) (C D b T x : ℝ) : ℝ :=
  ∫ y in x..b, speed n C D b T y

variable {n : ℕ} {C D b T x : ℝ}

theorem scale_pos (n : ℕ) (T x : ℝ) : 0 < scale n T x :=
  (exp_pos x).trans_le (le_max_left _ _)

theorem amplitude_pos (n : ℕ) (C D : ℝ) : 0 < amplitude n C D :=
  div_pos (exp_pos _) (by norm_num)

theorem speed_nonneg (n : ℕ) (C D b T x : ℝ) : 0 ≤ speed n C D b T x :=
  mul_nonneg (mul_pos (amplitude_pos n C D) (exp_pos _)).le (expNegInvGlue.nonneg _)

theorem speed_pos (n : ℕ) (C D T : ℝ) (hx : x < b) : 0 < speed n C D b T x :=
  mul_pos (mul_pos (amplitude_pos n C D) (exp_pos _))
    (expNegInvGlue.pos_of_pos (sub_pos.mpr hx))

theorem speed_zero (n : ℕ) (C D T : ℝ) (hx : b ≤ x) : speed n C D b T x = 0 := by
  rw [speed, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx), mul_zero]

theorem contDiff_speed (n : ℕ) (C D b T : ℝ) : ContDiff ℝ 1 (speed n C D b T) := by
  unfold speed phase
  fun_prop

theorem continuous_speed (n : ℕ) (C D b T : ℝ) : Continuous (speed n C D b T) :=
  (contDiff_speed n C D b T).continuous

theorem phi_zero (n : ℕ) (C D T : ℝ) (hx : b ≤ x) : phi n C D b T x = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans
    intervalIntegral.integral_zero
  intro y hy
  rw [uIcc_of_ge hx] at hy
  exact speed_zero n C D T hy.1

theorem phi_pos (n : ℕ) (C D T : ℝ) (hx : x < b) : 0 < phi n C D b T x :=
  intervalIntegral.integral_pos hx (continuous_speed n C D b T).continuousOn
    (fun y _ => speed_nonneg n C D b T y) ⟨x, left_mem_Icc.mpr hx.le, speed_pos n C D T hx⟩

theorem phi_nonneg (n : ℕ) (C D b T x : ℝ) : 0 ≤ phi n C D b T x := by
  rcases lt_or_ge x b with h | h
  · exact (phi_pos n C D T h).le
  · exact (phi_zero n C D T h).ge

/-- Function support, excluding the boundary where the cutoff is flat. -/
theorem support_phi (n : ℕ) (C D b T : ℝ) :
    Function.support (phi n C D b T) = Iio b := by
  ext x
  exact ⟨fun hx => lt_of_not_ge (fun h => hx (phi_zero n C D T h)),
    fun hx => (phi_pos n C D T hx).ne'⟩

theorem hasDerivAt_phi (n : ℕ) (C D b T x : ℝ) :
    HasDerivAt (phi n C D b T) (-speed n C D b T x) x := by
  have h := continuous_speed n C D b T
  exact intervalIntegral.integral_hasDerivAt_left (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem deriv_phi (n : ℕ) (C D b T : ℝ) :
    deriv (phi n C D b T) = -speed n C D b T :=
  funext fun x => (hasDerivAt_phi n C D b T x).deriv

theorem differentiable_phi (n : ℕ) (C D b T : ℝ) : Differentiable ℝ (phi n C D b T) :=
  fun x => (hasDerivAt_phi n C D b T x).differentiableAt

theorem contDiff_phi (n : ℕ) (C D b T : ℝ) : ContDiff ℝ 2 (phi n C D b T) := by
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨differentiable_phi n C D b T, by simp, ?_⟩
  rw [deriv_phi]
  exact (contDiff_speed n C D b T).neg

theorem deriv_phi_nonpos (n : ℕ) (C D b T x : ℝ) : deriv (phi n C D b T) x ≤ 0 := by
  rw [deriv_phi, Pi.neg_apply]
  exact neg_nonpos.mpr (speed_nonneg n C D b T x)

theorem deriv_phi_neg (n : ℕ) (C D T : ℝ) (hx : x < b) :
    deriv (phi n C D b T) x < 0 := by
  rw [deriv_phi, Pi.neg_apply]
  exact neg_neg_of_pos (speed_pos n C D T hx)

theorem abs_deriv_phi (n : ℕ) (C D b T x : ℝ) :
    |deriv (phi n C D b T) x| = speed n C D b T x := by
  rw [deriv_phi, Pi.neg_apply, abs_neg, abs_of_nonneg (speed_nonneg n C D b T x)]

theorem antitone_phi (n : ℕ) (C D b T : ℝ) : Antitone (phi n C D b T) :=
  antitone_of_deriv_nonpos (differentiable_phi n C D b T) (deriv_phi_nonpos n C D b T)

private theorem hasDerivAt_cutoff (y : ℝ) :
    HasDerivAt expNegInvGlue ((y⁻¹) ^ 2 * expNegInvGlue y) y := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y

theorem hasDerivAt_phase (hn : 0 < n) (C T x : ℝ) :
    HasDerivAt (phase n C T) (-(C * (exp x + exp ((-2 * T - x) / n)))) x := by
  have h := ((((hasDerivAt_id' x).const_sub (-2 * T)).div_const (n : ℝ)).exp.const_mul
    (n : ℝ)).sub (hasDerivAt_id' x).exp
  convert! h.const_mul C using 1
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The flat cutoff adds a nonnegative summand to the logarithmic
decay rate of the speed. No division by the speed is needed. -/
theorem hasDerivAt_speed (hn : 0 < n) (C D b T x : ℝ) :
    HasDerivAt (speed n C D b T)
      (-((C * (exp x + exp ((-2 * T - x) / n)) + ((b - x)⁻¹) ^ 2) *
        speed n C D b T x)) x := by
  have h := ((hasDerivAt_phase hn C T x).exp.const_mul (amplitude n C D)).mul
    ((hasDerivAt_cutoff (b - x)).comp x ((hasDerivAt_id' x).const_sub b))
  convert! h using 1
  simp only [speed, Function.comp_apply]
  ring

theorem deriv2_phi (hn : 0 < n) (C D b T x : ℝ) :
    deriv (deriv (phi n C D b T)) x =
      (C * (exp x + exp ((-2 * T - x) / n)) + ((b - x)⁻¹) ^ 2) * speed n C D b T x := by
  rw [deriv_phi, (hasDerivAt_speed hn C D b T x).neg.deriv, neg_neg]

/-- The profile satisfies the required differential inequality everywhere,
also at and above the cutoff. -/
theorem deriv2_phi_ge (hn : 0 < n) (hC : 0 < C) (D b T x : ℝ) :
    C * scale n T x * |deriv (phi n C D b T) x| ≤ deriv (deriv (phi n C D b T)) x := by
  rw [deriv2_phi hn, abs_deriv_phi]
  apply mul_le_mul_of_nonneg_right _ (speed_nonneg _ _ _ _ _ _)
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ hC.le) (sq_nonneg _)
  exact max_le (le_add_of_nonneg_right (exp_pos _).le) (le_add_of_nonneg_left (exp_pos _).le)

theorem deriv2_phi_nonneg (hn : 0 < n) (hC : 0 < C) (D b T x : ℝ) :
    0 ≤ deriv (deriv (phi n C D b T)) x :=
  (mul_nonneg (mul_pos hC (scale_pos _ _ _)).le (abs_nonneg _)).trans
    (deriv2_phi_ge hn hC D b T x)

theorem convex_phi (hn : 0 < n) (hC : 0 < C) (D b T : ℝ) :
    ConvexOn ℝ univ (phi n C D b T) := by
  refine convexOn_univ_of_deriv2_nonneg (differentiable_phi _ _ _ _ _) ?_
    (deriv2_phi_nonneg hn hC D b T)
  rw [deriv_phi]
  exact ((contDiff_speed n C D b T).differentiable (by simp)).neg

end UniformSkoda.TestFunction.Profile
