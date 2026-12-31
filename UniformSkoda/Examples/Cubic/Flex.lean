module

public import UniformSkoda.Examples.Cubic.Tangent
public import UniformSkoda.MongeAmpere.LogUnit

/-!
# The projective metric at the flex is not Ricci flat

Write S for the norm squared of the lift (1,y,z), D for the norm
squared of (1,y²,tz²), and w for the minor yz' − zy'. The metric
is |w|² D / S² up to scale. At the flex the Levi form of log D
vanishes, while that of log S is strictly positive.
-/

public section
noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open UniformSkoda.TestFunction UniformSkoda.MongeAmpere

namespace UniformSkoda.Examples.Cubic

namespace OnCubic

variable {t : ℂ} {f : Space 1 → Vec 3} {x : Space 1}

theorem scaled_det (h : OnCubic t f x) (b : ℝ) :
    (hessian (fun w => (fsPotential 1 ∘ f) w / b) x).det.re =
      ‖minor f x‖ ^ 2 * sectionMass (dual t f x) / (sectionMass (f x)) ^ 2 / b := by
  have hd : ContDiffAt ℂ 2 f x := h.analytic.contDiffAt
  have hp : ContDiffAt ℝ 2 (fsPotential 1) (f x) := contDiffAt_fsPotential 1 h.nonzero
  have h0 := fderiv_normalized_coord h.analytic.differentiableAt 0 h.normalized direction
  rw [det_hessian, levi_div_const (hp.comp x (hd.restrict_scalars ℝ)), levi_comp hp hd,
    plane_metric h.normalized.self_of_nhds h0]
  change 4 * (‖fderiv ℂ f x direction 1‖ ^ 2 + ‖fderiv ℂ f x direction 2‖ ^ 2 +
    ‖minor f x‖ ^ 2) / _ / b / 4 = _
  rw [h.tangent_components.1, h.tangent_components.2]
  simp only [sectionMass, dual, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, norm_mul, norm_neg, norm_one]
  ring

theorem levi_dual_zero (h : OnCubic t f x) (hz : f x 2 = 0) :
    levi (fsPotential 1 ∘ dual t f) x direction = 0 := by
  have hp : ContDiffAt ℝ 2 (fsPotential 1) (dual t f x) :=
    contDiffAt_fsPotential 1 (dual_ne_zero t f x)
  rw [levi_comp hp h.analytic_dual.contDiffAt, h.dual_deriv_zero hz]
  simp [levi, second]

private theorem log_relation {B C S D : ℝ} {w g : ℂ}
    (hB : 0 < B) (hC : 0 < C) (hS : 0 < S) (hD : 0 < D)
    (hw : w ≠ 0) (hg : g ≠ 0) (he : ‖w‖ ^ 2 * D / S ^ 2 / B = C * ‖g‖ ^ 2) :
    Real.log D = (Real.log (B * C) + (Real.log ‖g / w‖ + Real.log ‖g / w‖)) +
      (Real.log S + Real.log S) := by
  have hn := norm_ne_zero_iff.mpr hw
  have hn' := norm_ne_zero_iff.mpr hg
  have hl := congrArg Real.log he
  rw [Real.log_div (by positivity) hB.ne', Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hD.ne', Real.log_mul hC.ne' (by positivity)] at hl
  rw [Real.log_mul hB.ne' hC.ne', norm_div, Real.log_div hn' hn]
  simp only [Real.log_pow, Nat.cast_ofNat] at hl
  linarith

/-- No positive constant can turn the volume density of this metric
into a squared modulus of a holomorphic unit near a flex. -/
theorem no_unit (h : OnCubic t f x) (hz : f x 2 = 0) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {g : Space 1 → ℂ} (ha : AnalyticAt ℂ g x) (hn : g x ≠ 0)
    (he : ∀ᶠ w in 𝓝 x, (hessian (fun u => (fsPotential 1 ∘ f) u / b) w).det.re =
      c * ‖g w‖ ^ 2) : False := by
  have hm : ∀ᶠ w in 𝓝 x, ‖minor f w‖ ^ 2 * sectionMass (dual t f w) /
      (sectionMass (f w)) ^ 2 / b = c * ‖g w‖ ^ 2 := by
    filter_upwards [he, h.eventually] with w hw hw'
    exact (hw'.scaled_det b).symm.trans hw
  have hn' := norm_pos_iff.mpr hn
  have hpos : 0 < (hessian (fun u => (fsPotential 1 ∘ f) u / b) x).det.re := by
    rw [he.self_of_nhds]
    positivity
  have hw : minor f x ≠ 0 := by
    intro heq
    rw [h.scaled_det b, heq] at hpos
    simp at hpos
  let r := fun u => g u / minor f u
  let a := fun u => Real.log (b * c) + (Real.log ‖r u‖ + Real.log ‖r u‖)
  have har : AnalyticAt ℂ r x := ha.fun_div h.analytic_minor hw
  have hr : r x ≠ 0 := div_ne_zero hn hw
  have hd := (smooth_log_norm har hr).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  have had : ContDiffAt ℝ 2 a x := contDiffAt_const.add (hd.add hd)
  have hv : levi a x direction = 0 := by
    have hd' : ddbar a x = 0 := unit_ddbar _ har hr
    have hv' := ddbar_eval had direction
    rw [hd'] at hv'
    simpa using hv'.symm
  have hp : ContDiffAt ℝ 2 (fsPotential 1 ∘ f) x :=
    (contDiffAt_fsPotential 1 h.nonzero).comp x
      ((show ContDiffAt ℂ 2 f x from h.analytic.contDiffAt).restrict_scalars ℝ)
  have hl : fsPotential 1 ∘ dual t f =ᶠ[𝓝 x] a + ((fsPotential 1 ∘ f) + (fsPotential 1 ∘ f)) := by
    filter_upwards [hm, h.eventually, ha.continuousAt.eventually_ne hn,
      h.analytic_minor.continuousAt.eventually_ne hw] with z hzm hzf hzg hzw
    simpa only [fsPotential, Function.comp_apply, Pi.add_apply, Nat.cast_one, div_one, a, r]
      using log_relation hb hc (sectionMass_pos hzf.nonzero)
        (sectionMass_pos (dual_ne_zero t f z)) hzw hzg hzm
  have hzero := h.levi_dual_zero hz
  have hsum : ContDiffAt ℝ 2 ((fsPotential 1 ∘ f) + (fsPotential 1 ∘ f)) x := hp.add hp
  rw [levi_congr hl, levi_add had hsum, levi_add hp hp, hv] at hzero
  rw [det_hessian, levi_div_const hp] at hpos
  have hvan : levi (fsPotential 1 ∘ f) x direction = 0 := by linarith
  rw [hvan, zero_div, zero_div] at hpos
  exact lt_irrefl _ hpos

end OnCubic

end UniformSkoda.Examples.Cubic
