module

public import UniformSkoda.TestFunction.ProfileBounds
import Mathlib.Tactic

/-!
# Scalar trace inequalities in Li, Lemma 2.1

Let `E` denote the nonnegative trace of the gradient term and `K` the
trace of the curvature of `log h`. The upper bound on `K` is used in
both regions because the multiplier `Φ'` is nonpositive. Smooth extension
of the curvature in §2.1 supplies the relevant side of a two-sided bound.
-/

public section
noncomputable section

open Real Set

namespace UniformSkoda.TestFunction.Profile

/-- The lower-bound weight for the gradient trace in logarithmic coordinates. -/
@[expose] def traceWeight (n : ℕ) (T x : ℝ) : ℝ :=
  min (exp (-x)) (exp ((2 * T + x) / n))

/-- Scalar trace of the chain-rule expression for `Φ(log h)`. -/
@[expose] def traceValue (n : ℕ) (C D b T x E K : ℝ) : ℝ :=
  deriv (deriv (phi n C D b T)) x * E + deriv (phi n C D b T) x * K

/-- A choice of `C` giving a gap of one between `C * a` and `B`. -/
@[expose] def coefficient (a B : ℝ) : ℝ := (B + 1) / a

variable {n : ℕ} {C D b T x ε a B E K : ℝ}

theorem coefficient_pos (ha : 0 < a) (hB : 0 ≤ B) : 0 < coefficient a B :=
  div_pos (by linarith) ha

theorem coefficient_gap (ha : 0 < a) (B : ℝ) : coefficient a B * a - B = 1 := by
  rw [coefficient, div_mul_cancel₀ _ ha.ne']
  ring

theorem traceWeight_pos (n : ℕ) (T x : ℝ) : 0 < traceWeight n T x :=
  lt_min (exp_pos _) (exp_pos _)

/-- The two competing scales are exactly reciprocal. -/
theorem scale_mul_traceWeight (n : ℕ) (T x : ℝ) :
    scale n T x * traceWeight n T x = 1 := by
  have he : (2 * T + x) / n = -((-2 * T - x) / n) := by ring
  rw [scale, traceWeight, he, exp_neg, exp_neg]
  rcases le_total (exp x) (exp ((-2 * T - x) / n)) with h | h
  · rw [max_eq_right h, min_eq_right ((inv_le_inv₀ (exp_pos _) (exp_pos _)).mpr h),
      mul_inv_cancel₀ (exp_pos _).ne']
  · rw [max_eq_left h, min_eq_left ((inv_le_inv₀ (exp_pos _) (exp_pos _)).mpr h),
      mul_inv_cancel₀ (exp_pos _).ne']

/-- The trace vanishes on and beyond the flat boundary. -/
theorem traceValue_zero (hn : 0 < n) (C D T E K : ℝ) (hx : b ≤ x) :
    traceValue n C D b T x E K = 0 := by
  rw [traceValue, deriv2_phi_zero hn C D T hx, deriv_phi_zero n C D T hx,
    zero_mul, zero_mul, zero_add]

/-- In the region with a quantitative gradient estimate, the trace
dominates the speed times the fixed gap between the two constants. -/
theorem traceValue_ge (hn : 0 < n) (hC : 0 < C) (D b : ℝ) (ha : 0 < a)
    (hE : a * traceWeight n T x ≤ E) (hK : K ≤ B) :
    (C * a - B) * |deriv (phi n C D b T) x| ≤ traceValue n C D b T x E K := by
  calc
    _ = C * a * (scale n T x * traceWeight n T x) * |deriv (phi n C D b T) x| +
        deriv (phi n C D b T) x * B := by
      rw [scale_mul_traceWeight, abs_of_nonpos (deriv_phi_nonpos n C D b T x)]
      ring
    _ = C * scale n T x * |deriv (phi n C D b T) x| * (a * traceWeight n T x) +
        deriv (phi n C D b T) x * B := by ring
    _ ≤ traceValue n C D b T x E K :=
      add_le_add (mul_le_mul (deriv2_phi_ge hn hC D b T x) hE
        (mul_pos ha (traceWeight_pos _ _ _)).le (deriv2_phi_nonneg hn hC D b T x))
        (mul_le_mul_of_nonpos_left hK (deriv_phi_nonpos n C D b T x))

theorem traceValue_nonneg (hn : 0 < n) (hC : 0 < C) (D b : ℝ) (ha : 0 < a)
    (hgap : B ≤ C * a) (hE : a * traceWeight n T x ≤ E) (hK : K ≤ B) :
    0 ≤ traceValue n C D b T x E K :=
  (mul_nonneg (sub_nonneg.mpr hgap) (abs_nonneg _)).trans
    (traceValue_ge hn hC D b ha hE hK)

theorem traceValue_pos (hn : 0 < n) (hC : 0 < C) (D : ℝ) (ha : 0 < a)
    (hgap : B < C * a) (hE : a * traceWeight n T x ≤ E) (hK : K ≤ B) (hx : x < b) :
    0 < traceValue n C D b T x E K :=
  (mul_pos (sub_pos.mpr hgap) (abs_pos.mpr (deriv_phi_neg n C D T hx).ne)).trans_le
    (traceValue_ge hn hC D b ha hE hK)

/-- The explicit bound applies in particular to the fixed band
`[b - log 2, b - ε]`, and its left hand side is independent of `T`. -/
theorem traceValue_band_ge (hn : 0 < n) (hC : 0 < C) (D : ℝ) (ha : 0 < a)
    (hgap : B < C * a) (hE : a * traceWeight n T x ≤ E) (hK : K ≤ B)
    (hε : 0 < ε) (hx : x ≤ b - ε) :
    (C * a - B) * speedFloor n C D b ε ≤ traceValue n C D b T x E K :=
  (mul_le_mul_of_nonneg_left (speedFloor_le_abs_deriv n hC D T hε hx)
    (sub_pos.mpr hgap).le).trans (traceValue_ge hn hC D b ha hE hK)

/-- At the inner scale the gradient trace may degenerate. Its
nonnegativity and the uniform bound on the speed still suffice. -/
theorem traceValue_lower_bound (hn : 0 < n) (hC : 0 < C) (b : ℝ) (hB : 0 ≤ B)
    (hx : -2 * T - D ≤ x) (hE : 0 ≤ E) (hK : K ≤ B) :
    -(B / 3) ≤ traceValue n C D b T x E K := by
  have hd : -(1 / 3 : ℝ) ≤ deriv (phi n C D b T) x :=
    (abs_le.mp (abs_deriv_phi_le n hC b hx)).1
  calc
    -(B / 3) = -(1 / 3 : ℝ) * B := by ring
    _ ≤ deriv (phi n C D b T) x * B := mul_le_mul_of_nonneg_right hd hB
    _ ≤ deriv (phi n C D b T) x * K :=
      mul_le_mul_of_nonpos_left hK (deriv_phi_nonpos n C D b T x)
    _ ≤ traceValue n C D b T x E K :=
      le_add_of_nonneg_left (mul_nonneg (deriv2_phi_nonneg hn hC D b T x) hE)

end UniformSkoda.TestFunction.Profile
