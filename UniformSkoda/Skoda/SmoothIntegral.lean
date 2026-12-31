module

public import UniformSkoda.Skoda.LocalControl
public import PshLines.SmoothPlurisubharmonic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# Local integral bound under a lower Levi bound

Add a quadratic potential to use the same ball submean inequality as
the singular estimate. The ball of radius twice r about the good point
contains the original ball and lies inside the domain of the Levi bound.
-/

public section
noncomputable section

open Set Metric MeasureTheory PshLines
open scoped ContDiff InnerProductSpace

namespace UniformSkoda

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

/-- A lower bound at one point controls the local integral of a nonpositive
smooth quasi-psh function on the smaller ball. -/
theorem smooth_nonpositive_local_L1
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (c : E) {r C H : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C)
    (hupper : ∀ x ∈ closedBall c (3 * r), f x ≤ 0)
    (hlevi : ∀ x ∈ closedBall c (3 * r), ∀ v : E,
      -(4 * C * ‖v‖ ^ 2) ≤ fderiv ℝ (fderiv ℝ f) x v v +
        fderiv ℝ (fderiv ℝ f) x (Complex.I • v) (Complex.I • v))
    {y : E} (hy : y ∈ ball c r) (hpoint : -H ≤ f y) :
    (∫ x in ball c r, -f x) ≤
      volume.real (ball (0 : E) (2 * r)) * (H + 9 * C * r ^ 2) := by
  let q : E → ℝ := fun x => ‖-c + x‖ ^ 2
  have hq : ContDiff ℝ 2 q := (contDiff_const.add contDiff_id).norm_sq ℝ
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hc : ContDiff ℝ 2 (C • q) := hq.const_smul C
  have hg : ContDiff ℝ 2 (f + C • q) := hf₂.add hc
  have hp : DiscPshOn (fun x => ((f + C • q) x : EReal)) (closedBall c (3 * r)) := by
    apply discPshOn_of_levi_nonneg hg
    intro x hx v
    have hquad : leviForm q x v = ‖v‖ ^ 2 := by
      let A := ContinuousLinearMap.id ℝ E
      change leviForm (fun z => ‖-c + A z‖ ^ 2) x v = _
      unfold leviForm
      rw [realHessian_comp_affine (contDiff_norm_sq ℝ) A,
          realHessian_comp_affine (contDiff_norm_sq ℝ) A]
      exact leviForm_norm_sq (-c + x) v
    rw [leviForm_add hf₂.contDiffAt hc.contDiffAt,
        leviForm_smul hq.contDiffAt, hquad, leviForm, realHessian_eq_fderiv,
        realHessian_eq_fderiv]
    linarith [hlevi x hx v]
  have hsub : closedBall y (2 * r) ⊆ closedBall c (3 * r) := by
    intro x hx
    rw [mem_closedBall] at hx ⊢
    linarith [dist_triangle x y c, mem_ball.mp hy]
  have hmean := Skoda.value_mul_measure_le_integral hp volume y (by positivity) hsub
    (EReal.coe_ne_bot _)
  simp only [EReal.toReal_coe] at hmean
  have hint {g : E → ℝ} (hg : Continuous g) : IntegrableOn g (ball y (2 * r)) volume :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall y (2 * r))).mono_set
      ball_subset_closedBall
  have hcont := hg.continuous
  have hvol : volume.real (ball y (2 * r)) = volume.real (ball (0 : E) (2 * r)) := by
    rw [Measure.real, Measure.addHaar_ball_center]
    rfl
  calc
    _ ≤ ∫ x in ball y (2 * r), -f x := by
      apply setIntegral_mono_set (hint hf.continuous.neg)
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact neg_nonneg.mpr (hupper x (hsub (ball_subset_closedBall hx)))
      · apply Filter.Eventually.of_forall
        intro x hx
        exact mem_ball.mpr (by linarith [dist_triangle x c y, mem_ball.mp hx, mem_ball.mp hy, dist_comm c y])
    _ ≤ ∫ x in ball y (2 * r), 9 * C * r ^ 2 - (f + C • q) x := by
      apply setIntegral_mono_on (hint hf.continuous.neg)
        (hint (continuous_const.sub hcont)) measurableSet_ball
      intro x hx
      have hb := mem_closedBall.mp (hsub (ball_subset_closedBall hx))
      rw [dist_eq_norm, sub_eq_neg_add] at hb
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
      change -f x ≤ 9 * C * r ^ 2 - (f x + C * ‖-c + x‖ ^ 2)
      linarith [mul_le_mul_of_nonneg_left hsq hC]
    _ ≤ _ := by
      rw [integral_sub (hint continuous_const) (hint hcont), setIntegral_const, smul_eq_mul, hvol]
      have hlow : -H ≤ (f + C • q) y :=
        hpoint.trans (le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg _)))
      linarith [mul_le_mul_of_nonneg_right hlow
        (show 0 ≤ volume.real (ball (0 : E) (2 * r)) from ENNReal.toReal_nonneg)]

end UniformSkoda
