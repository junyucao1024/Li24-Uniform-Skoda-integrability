module

public import UniformSkoda.TestFunction.ProfileTrace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The uniform scalar test function of Li, §2.1

Theorem `uniform_profile` records the estimates for `x = log h` in one
place. The final statements use the original height `h` and radius
`r = |t|`, with a concrete choice of the differential inequality
constant in terms of the trace and curvature bounds.
-/

public section
noncomputable section

open Real Set

namespace UniformSkoda.TestFunction.Profile

variable {n : ℕ} {C D b T x ε a B δ r h E K : ℝ}

/-- Inside the nonzero locus this yields precisely the logarithmic
derivative used in Lemma 2.1, with the flat cutoff contribution. -/
theorem hasDerivAt_log_abs_deriv (hn : 0 < n) (C D T : ℝ) (hx : x < b) :
    HasDerivAt (fun y => log |deriv (phi n C D b T) y|)
      (-(C * (exp x + exp ((-2 * T - x) / n)) + ((b - x)⁻¹) ^ 2)) x := by
  simp_rw [abs_deriv_phi]
  have hs := (speed_pos n C D T hx).ne'
  convert! (hasDerivAt_speed hn C D b T x).log hs using 1
  rw [← neg_mul, mul_div_cancel_right₀ _ hs]

/-- A single positive lower bound works on every fixed inner sub-band
of the annulus, for all `T ≥ D`. The trace conclusions apply wherever
the indicated numerical gradient and curvature estimates hold. -/
theorem uniform_profile (hn : 0 < n) (hC : 0 < C) (hD : 0 ≤ D) (hb : b ≤ 0)
    (ha : 0 < a) (hB : 0 ≤ B) (hgap : B < C * a) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, D ≤ T →
      let Φ := phi n C D b T
      ContDiff ℝ 2 Φ ∧ Antitone Φ ∧ ConvexOn ℝ univ Φ ∧ Function.support Φ = Iio b ∧
      (∀ x, 0 ≤ Φ x ∧ C * scale n T x * |deriv Φ x| ≤ deriv (deriv Φ) x) ∧
      (∀ x, x < b → deriv Φ x < 0) ∧
      (∀ x, -2 * T - D ≤ x → Φ x ≤ T ∧ |deriv Φ x| ≤ 1 / 3) ∧
      (∀ x E K, -2 * T - D ≤ x → 0 ≤ E → K ≤ B → -(B / 3) ≤ traceValue n C D b T x E K) ∧
      (∀ x E K, a * traceWeight n T x ≤ E → K ≤ B → 0 ≤ traceValue n C D b T x E K ∧
        (x ∈ Icc (b - log 2) (b - ε) → c ≤ traceValue n C D b T x E K)) := by
  refine ⟨(C * a - B) * speedFloor n C D b ε,
    mul_pos (sub_pos.mpr hgap) (speedFloor_pos n C D b hε), ?_⟩
  intro T hT
  exact ⟨contDiff_phi n C D b T, antitone_phi n C D b T, convex_phi hn hC D b T,
    support_phi n C D b T, fun x => ⟨phi_nonneg _ _ _ _ _ _, deriv2_phi_ge hn hC D b T x⟩,
    fun _ hx => deriv_phi_neg n C D T hx,
    fun _ hx => ⟨phi_le n hC hD hb hT hx, abs_deriv_phi_le n hC b hx⟩,
    fun _ _ _ hx hE hK => traceValue_lower_bound hn hC b hB hx hE hK,
    fun _ _ _ hE hK => ⟨traceValue_nonneg hn hC D b ha hgap.le hE hK,
      fun hx => traceValue_band_ge hn hC D ha hgap hE hK hε hx.2⟩⟩

/-- Test function as a function of the positive height, with `r = |t|`. -/
@[expose] def test (n : ℕ) (C D δ r h : ℝ) : ℝ :=
  phi n C D (log δ) (-log r) (log h)

theorem contDiffOn_test (n : ℕ) (C D δ r : ℝ) :
    ContDiffOn ℝ 2 (test n C D δ r) (Ioi 0) := by
  intro h hh
  exact ((contDiff_phi n C D (log δ) (-log r)).contDiffAt.comp h
    (Real.contDiffAt_log.mpr (ne_of_gt hh))).contDiffWithinAt

theorem test_zero (n : ℕ) (C D r : ℝ) (hδ : 0 < δ) (hh : δ ≤ h) :
    test n C D δ r h = 0 :=
  phi_zero n C D (-log r) (log_le_log hδ hh)

theorem log_lower (hr : 0 < r) (hh : exp (-D) * r ^ 2 ≤ h) :
    -2 * (-log r) - D ≤ log h := by
  have hl := log_le_log (by positivity) hh
  rw [log_mul (exp_pos _).ne' (pow_ne_zero _ hr.ne'), log_exp, log_pow, Nat.cast_ofNat] at hl
  linarith

/-- The height of the test function never exceeds `-log r` on the
specified range, beginning at a fixed multiple of `r²`. -/
theorem test_bounds (n : ℕ) (hC : 0 < C) (hD : 0 ≤ D) (hδ : 0 < δ) (hδ' : δ < 1)
    (hr : 0 < r) (hr' : r ≤ exp (-D)) (hh : exp (-D) * r ^ 2 ≤ h) :
    0 ≤ test n C D δ r h ∧ test n C D δ r h ≤ -log r := by
  have hr'' := (log_le_iff_le_exp hr).mpr hr'
  exact ⟨phi_nonneg _ _ _ _ _ _, phi_le n hC hD (log_nonpos hδ.le hδ'.le)
    (by linarith) (log_lower hr hh)⟩

/-- The logarithmic weight agrees with the two powers in the original
gradient trace estimate. -/
theorem traceWeight_log (n : ℕ) (hr : 0 < r) (hh : 0 < h) :
    traceWeight n (-log r) (log h) =
      min (1 / h) (h ^ ((1 : ℝ) / n) * r ^ ((-2 : ℝ) / n)) := by
  rw [traceWeight, exp_neg, exp_log hh, one_div, rpow_def_of_pos hh, rpow_def_of_pos hr,
    ← exp_add]
  congr 2
  ring

theorem traceWeight_log_ratio (n : ℕ) (hr : 0 < r) (hh : 0 < h) :
    traceWeight n (-log r) (log h) = min h⁻¹ ((h / r ^ 2) ^ (1 / (n : ℝ))) := by
  rw [traceWeight, exp_neg, exp_log hh, rpow_def_of_pos (by positivity : 0 < h / r ^ 2),
    log_div hh.ne' (pow_ne_zero _ hr.ne'), log_pow, Nat.cast_ofNat]
  congr 2
  ring

theorem log_mem_band (hδ : 0 < δ) (hh : h ∈ Icc (δ / 2) (δ * exp (-ε))) :
    log h ∈ Icc (log δ - log 2) (log δ - ε) := by
  have hlo := log_le_log (by positivity) hh.1
  have hhi := log_le_log (lt_of_lt_of_le (by positivity) hh.1) hh.2
  rw [log_div hδ.ne' (by norm_num)] at hlo
  rw [log_mul hδ.ne' (exp_pos _).ne', log_exp, ← sub_eq_add_neg] at hhi
  exact ⟨hlo, hhi⟩

/-- The chosen multiplicative band has nonempty interior as soon as
`0 < ε < log 2`. Its upper endpoint is strictly below the cutoff. -/
theorem band_endpoints (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε < log 2) :
    δ / 2 < δ * exp (-ε) ∧ δ * exp (-ε) < δ := by
  constructor
  · rw [div_eq_mul_inv]
    apply mul_lt_mul_of_pos_left _ hδ
    rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_neg]
    exact exp_lt_exp.mpr (neg_lt_neg hε')
  · exact mul_lt_of_lt_one_right hδ (exp_lt_one_iff.mpr (by linarith))

/-- Choosing `C = (B + 1)/a` makes the positive bound equal to the
fixed speed floor. Both conclusions apply in the original variables. -/
theorem trace_estimates (hn : 0 < n) (ha : 0 < a) (hB : 0 ≤ B) (D : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) (hr : 0 < r) (hh : 0 < h)
    (hE : a * min (1 / h) (h ^ ((1 : ℝ) / n) * r ^ ((-2 : ℝ) / n)) ≤ E) (hK : K ≤ B) :
    let C := coefficient a B
    let L := traceValue n C D (log δ) (-log r) (log h) E K
    0 ≤ L ∧ (h ∈ Icc (δ / 2) (δ * exp (-ε)) → speedFloor n C D (log δ) ε ≤ L) := by
  have hC := coefficient_pos ha hB
  have hgap : B < coefficient a B * a := by linarith [coefficient_gap ha B]
  rw [← traceWeight_log n hr hh] at hE
  refine ⟨traceValue_nonneg hn hC D _ ha hgap.le hE hK, fun hx => ?_⟩
  have hbound := traceValue_band_ge hn hC D ha hgap hE hK hε (log_mem_band hδ hx).2
  rwa [coefficient_gap ha B, one_mul] at hbound

end UniformSkoda.TestFunction.Profile
