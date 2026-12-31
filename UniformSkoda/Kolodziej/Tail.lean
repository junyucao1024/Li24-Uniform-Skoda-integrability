module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Exponential sublevel bounds with an explicit constant

The argument only tests smooth potentials. Use dimension `n + 1` in
the geometric majorant to obtain strict decay even in dimension zero.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace UniformSkoda.Kolodziej

/-- The length scale is logarithmic in the Skoda bound. -/
def scale (n : ℕ) (α A : ℝ) := Real.log ((A + 1) * 4 ^ (n + 1)) / α

variable {α A u : ℝ} {n k : ℕ}

theorem scale_pos (n : ℕ) (hα : 0 < α) (hA : 0 < A) : 0 < scale n α A := by
  apply div_pos _ hα
  apply Real.log_pos
  exact one_lt_mul_of_lt_of_le (by linarith) (one_le_pow₀ (by norm_num))

theorem tail {M : Type*} [MeasurableSpace M] {μ : Measure M} {ψ : M → ℝ}
    (hα : 0 < α) (hA : 0 < A)
    (hψ : Measurable ψ)
    (hint : (∫⁻ x, ENNReal.ofReal (Real.exp (-α * ψ x)) ∂μ) ≤ ENNReal.ofReal A)
    (u : ℝ) :
    μ.real {x | ψ x < -u} ≤ A / Real.exp (α * u) := by
  let U := {x | ψ x < -u}
  have h : ENNReal.ofReal (Real.exp (α * u)) * μ U ≤ ENNReal.ofReal A := by
    rw [← setLIntegral_const]
    refine le_trans ?_ hint
    refine le_trans (b := ∫⁻ x in U, ENNReal.ofReal (Real.exp (-α * ψ x)) ∂μ) ?_
      (setLIntegral_le_lintegral _ _)
    apply setLIntegral_mono' (measurableSet_lt hψ measurable_const)
    intro x hx
    change ψ x < -u at hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal hA.le] at h'
  rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h'

/-- At level `k` a test at height `k C` beats the geometric target. -/
theorem exponential_decay (hα : 0 < α) (hA : 0 < A) (hk : 0 < k)
    (hu : k * scale n α A ≤ u) :
    A / Real.exp (α * u) < ((1 / 4 : ℝ) ^ k) ^ (n + 1) := by
  have hpow : A < (A + 1) ^ k := by
    exact (lt_add_one A).trans_le (le_self_pow₀ (by linarith) hk.ne')
  have hid : Real.exp (α * scale n α A) = (A + 1) * 4 ^ (n + 1) := by
    unfold scale
    rw [mul_div_cancel₀ _ hα.ne', Real.exp_log (by positivity)]
  have hlt : A * (4 ^ k) ^ (n + 1) < Real.exp (α * u) := by
    calc
      _ < (A + 1) ^ k * (4 ^ k) ^ (n + 1) :=
        mul_lt_mul_of_pos_right hpow (by positivity)
      _ = Real.exp (k * (α * scale n α A)) := by
        rw [Real.exp_natCast_mul, hid, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k]
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hu hα.le)
  rw [one_div, inv_pow, inv_pow, ← one_div,
    div_lt_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  exact hlt

end UniformSkoda.Kolodziej
