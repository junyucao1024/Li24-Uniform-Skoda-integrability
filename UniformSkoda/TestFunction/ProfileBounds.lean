module

public import UniformSkoda.TestFunction.ProfileSmooth
import Mathlib.Tactic

/-!
# Uniform size estimates for the profile in Lemma 2.1

For a fixed loss `D`, the lower bound `h ≥ exp (-D) * |t|²` places
`x = log h` in the half-line `x ≥ -2 * T - D`. On this whole range
the normalized speed is at most one third. The positive lower bound
on bands a fixed distance below the cutoff is independent of `T`.
-/

public section
noncomputable section

open Real Set

namespace UniformSkoda.TestFunction.Profile

variable {n : ℕ} {C D b T x ε : ℝ}

private theorem glue_le_one (y : ℝ) : expNegInvGlue y ≤ 1 := by
  unfold expNegInvGlue
  split
  · exact zero_le_one
  · exact exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (by linarith)))

theorem speed_le (n : ℕ) (hC : 0 < C) (b : ℝ) (hx : -2 * T - D ≤ x) :
    speed n C D b T x ≤ 1 / 3 := by
  have hp : phase n C T x ≤ C * ((n : ℝ) * exp (D / n)) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    refine (sub_le_self _ (exp_pos x).le).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg n))
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  calc
    speed n C D b T x ≤ amplitude n C D * exp (phase n C T x) :=
      mul_le_of_le_one_right (mul_pos (amplitude_pos n C D) (exp_pos _)).le (glue_le_one _)
    _ ≤ amplitude n C D * exp (C * ((n : ℝ) * exp (D / n))) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hp) (amplitude_pos n C D).le
    _ = 1 / 3 := by
      rw [amplitude, div_mul_eq_mul_div, ← exp_add, neg_add_cancel, exp_zero]

theorem abs_deriv_phi_le (n : ℕ) (hC : 0 < C) (b : ℝ) (hx : -2 * T - D ≤ x) :
    |deriv (phi n C D b T) x| ≤ 1 / 3 := by
  rw [abs_deriv_phi]
  exact speed_le n hC b hx

/-- The cutoff is at most `2 * T + D` from the left endpoint when
`b ≤ 0`. Taking `T ≥ D` makes this at most `3 * T`. -/
theorem phi_le (n : ℕ) (hC : 0 < C) (hD : 0 ≤ D) (hb : b ≤ 0)
    (hT : D ≤ T) (hx : -2 * T - D ≤ x) : phi n C D b T x ≤ T := by
  rcases le_total x b with h | h
  · calc
      phi n C D b T x ≤ ∫ _y in x..b, (1 / 3 : ℝ) := by
        exact intervalIntegral.integral_mono_on h
          ((continuous_speed n C D b T).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
          (fun _ hy => speed_le n hC b (hx.trans hy.1))
      _ ≤ T := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        linarith
  · rw [phi_zero n C D T h]
    exact hD.trans hT

/-- A positive uniform lower bound for the speed up to `b - ε`. -/
@[expose] def speedFloor (n : ℕ) (C D b ε : ℝ) : ℝ :=
  amplitude n C D * exp (-(C * exp b)) * expNegInvGlue ε

theorem speedFloor_pos (n : ℕ) (C D b : ℝ) (hε : 0 < ε) :
    0 < speedFloor n C D b ε :=
  mul_pos (mul_pos (amplitude_pos n C D) (exp_pos _)) (expNegInvGlue.pos_of_pos hε)

/-- This estimate holds even to the left of the prescribed compact band. -/
theorem speedFloor_le_abs_deriv (n : ℕ) (hC : 0 < C) (D T : ℝ) (hε : 0 < ε)
    (hx : x ≤ b - ε) : speedFloor n C D b ε ≤ |deriv (phi n C D b T) x| := by
  have hp : -(C * exp b) ≤ phase n C T x := by
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ hC.le
    have ha := exp_le_exp.mpr (show x ≤ b by linarith)
    have hc := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (exp_pos ((-2 * T - x) / n)).le
    linarith
  rw [abs_deriv_phi]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hp) (amplitude_pos n C D).le)
    (expNegInvGlue.monotone (show ε ≤ b - x by linarith)) (expNegInvGlue.nonneg _)
    (mul_pos (amplitude_pos n C D) (exp_pos _)).le

/-- A single constant works for all parameters `T` and all points of
the fixed log-band inside the annulus of Lemma 2.1. -/
theorem exists_speed_lower_bound (n : ℕ) (hC : 0 < C) (D b : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, ∀ x ∈ Icc (b - log 2) (b - ε),
      c ≤ |deriv (phi n C D b T) x| :=
  ⟨speedFloor n C D b ε, speedFloor_pos n C D b hε, fun T _ hx =>
    speedFloor_le_abs_deriv n hC D T hε hx.2⟩

theorem deriv_phi_zero (n : ℕ) (C D T : ℝ) (hx : b ≤ x) :
    deriv (phi n C D b T) x = 0 := by
  rw [deriv_phi, Pi.neg_apply, speed_zero n C D T hx, neg_zero]

theorem deriv2_phi_zero (hn : 0 < n) (C D T : ℝ) (hx : b ≤ x) :
    deriv (deriv (phi n C D b T)) x = 0 := by
  rw [deriv2_phi hn, speed_zero n C D T hx, mul_zero]

end UniformSkoda.TestFunction.Profile
