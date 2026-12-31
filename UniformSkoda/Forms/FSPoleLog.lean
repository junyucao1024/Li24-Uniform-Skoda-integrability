module

public import UniformSkoda.Forms.FSPositive
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Disc tests for a logarithm with zeros

Li §1, the PSH test in Theorem 1.3. The extended logarithm equals
negative infinity at a zero. At a nonzero centre the scalar Jensen
formula applies. The isolated zeros of the analytic function on the
circle do not change its nonnegative deficit integral.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped ENNReal

namespace UniformSkoda

/-- A disc test only depends on the function inside its domain. -/
theorem CircleSubmeanOn.congr {U : Set ℂ} {φ ψ : ℂ → EReal}
    (h : CircleSubmeanOn φ U) (he : EqOn φ ψ U) : CircleSubmeanOn ψ U := by
  intro c r hr hd C hC
  have h' := h c r hr hd C fun z hz => (he (hd hz)).trans_le (hC z hz)
  have he' (θ : ℝ) := he (hd (circleMap_mem_closedBall c hr.le θ))
  simpa only [he', he (hd (mem_closedBall_self hr.le))] using h'

private theorem ae_circle_ne_zero {c : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall c |r|)) (hc : f c ≠ 0) :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)), f (circleMap c r θ) ≠ 0 := by
  have h := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_closedBall).resolve_left
    (fun h => hc (h (mem_closedBall_self (abs_nonneg r))))
  have hs : ∀ᶠ z in codiscreteWithin (sphere c |r|), f z ≠ 0 :=
    h.filter_mono (codiscreteWithin_mono sphere_subset_closedBall)
  apply ae_restrict_le_codiscreteWithin measurableSet_Ioc
  exact codiscreteWithin_mono (subset_univ _) (circleMap_preimage_codiscrete hr.ne' hs)

/-- The logarithm of the norm of a holomorphic function satisfies the
extended-real circle test, even on a disc where it is identically
negative infinity. -/
theorem circleSubmeanOn_log_norm {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    CircleSubmeanOn (fun z => ENNReal.log (ENNReal.ofReal ‖f z‖)) U := by
  intro c r hr hd C hC
  simp only [Nat.cast_ofNat]
  have hp : 0 < 2 * Real.pi := by positivity
  by_cases hc : f c = 0
  · rw [hc, norm_zero, ENNReal.ofReal_zero, ENNReal.log_zero,
      EReal.sub_bot (EReal.coe_ne_bot C),
      EReal.toENNReal_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
    exact le_top
  have hd' : closedBall c |r| ⊆ U := by rwa [abs_of_pos hr]
  have ha := (hf.analyticOnNhd hU).mono hd'
  let φ := fun z => Real.log ‖f z‖
  have hi : CircleIntegrable φ c r :=
    (ha.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  let w := fun θ => C - φ (circleMap c r θ)
  have hwi : IntegrableOn w (Ioc 0 (2 * Real.pi)) volume := (intervalIntegrable_const.sub hi).1
  have he := ae_circle_ne_zero hr ha hc
  have hwn : 0 ≤ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] w := by
    filter_upwards [he] with θ hθ
    have hu := hC _ (circleMap_mem_closedBall c hr.le θ)
    dsimp only at hu
    rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr hθ)] at hu
    exact sub_nonneg.mpr (EReal.coe_le_coe_iff.mp hu)
  have hm : φ c ≤ Real.circleAverage φ c r := log_norm_submean hr ha hc
  rw [Real.circleAverage, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hp] at hm
  calc
    _ = ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (w θ) := by
      apply lintegral_congr_ae
      filter_upwards [he] with θ hθ
      rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr hθ), ← EReal.coe_sub,
        EReal.real_coe_toENNReal]
    _ = ENNReal.ofReal (2 * Real.pi * C - ∫ θ in 0..2 * Real.pi, φ (circleMap c r θ)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hwi hwn, ← intervalIntegral.integral_of_le hp.le]
      unfold w
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
    _ ≤ _ := by
      rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr hc), ← EReal.coe_sub,
        EReal.real_coe_toENNReal, ← ENNReal.ofReal_mul hp.le]
      apply ENNReal.ofReal_le_ofReal
      change _ ≤ 2 * Real.pi * (C - φ c)
      nlinarith

end UniformSkoda
