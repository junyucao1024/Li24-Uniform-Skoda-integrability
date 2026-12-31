module

public import UniformSkoda.Integration.Deriv
public import UniformSkoda.TestFunction.Trace
public import PshLines.LeviForm
import Mathlib.Tactic

/-!
# Mixed derivatives and real directional Laplacians

We use twice each Wirtinger derivative, so the contraction against
`v vᴴ` is the real Laplacian on the line with direction `v`. This is
also four times the normalization used in the distributional PSH library.
-/

public section
noncomputable section

open Filter Complex UniformSkoda.TestFunction
open scoped Topology

namespace UniformSkoda.Integration

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℂ) → ℝ} {x : ι → ℂ}

private def barred (i : ι) : ((ι → ℂ) →L[ℝ] ℝ) →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (axis i)) +
    I • ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (I • axis i))

private theorem dzbar_ofReal (hf : DifferentiableAt ℝ f x) (i : ι) :
    dzbar i (fun y => (f y : ℂ)) x = barred i (fderiv ℝ f x) := by
  have h : HasFDerivAt (fun y => (f y : ℂ)) (ofRealCLM.comp (fderiv ℝ f x)) x :=
    ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  rw [dzbar, h.fderiv]
  rfl

theorem dd_ofReal (hf : ContDiffAt ℝ 2 f x) (i j : ι) :
    let A := fderiv ℝ (fderiv ℝ f) x
    dd i j (fun y => (f y : ℂ)) x =
      ↑(A (axis i) (axis j) + A (I • axis i) (I • axis j)) +
      I * ↑(A (axis i) (I • axis j) - A (I • axis i) (axis j)) := by
  have he : dzbar j (fun y => (f y : ℂ)) =ᶠ[𝓝 x] barred j ∘ (fderiv ℝ f) := by
    filter_upwards [hf.eventually (by decide)] with y hy
    exact dzbar_ofReal (hy.differentiableAt (by decide)) j
  have hd := (barred j).hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  dsimp only [dd, dz]
  rw [he.fderiv_eq, hd.fderiv]
  simp [barred]
  ring_nf
  simp

omit [Fintype ι] [DecidableEq ι] in
private theorem split_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℂ) (v : E) : a • v = a.re • v + a.im • (I • v) := by
  rw [← coe_smul, ← coe_smul, ← mul_smul, ← add_smul, re_add_im]

private theorem cross_term (hf : ContDiffAt ℝ 2 f x) (i j : ι) (a b : ℂ) :
    let A := fderiv ℝ (fderiv ℝ f) x
    (a * star b * dd i j (fun y => (f y : ℂ)) x).re =
      A (a • axis i) (b • axis j) + A (I • (a • axis i)) (I • (b • axis j)) := by
  dsimp only
  rw [dd_ofReal hf, smul_smul I, smul_smul I, split_smul a, split_smul b, split_smul (I * a),
    split_smul (I * b)]
  simp [mul_re, mul_im, map_add, map_smul]
  ring

theorem sum_axis (v : ι → ℂ) : ∑ i, v i • axis i = v := by
  ext i
  simp [Finset.sum_apply, axis, Pi.single_apply]

omit [DecidableEq ι] in
private theorem bilinear_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (v : ι → E) :
    (∑ i, ∑ j, A (v i) (v j)) = A (∑ i, v i) (∑ j, v j) := by
  rw [map_sum]
  simp [map_sum]
  exact Finset.sum_comm

/-- Complex mixed derivatives recover the Levi form in every direction. -/
theorem sum_dd_eq_levi (hf : ContDiffAt ℝ 2 f x) (v : ι → ℂ) :
    (∑ i, ∑ j, v i * star (v j) * dd i j (fun y => (f y : ℂ)) x).re = levi f x v := by
  simp only [re_sum, cross_term hf, Finset.sum_add_distrib]
  rw [bilinear_sum, bilinear_sum, ← Finset.smul_sum, sum_axis]
  rfl

/-- Connect the two choices of normalization of the Levi form. -/
theorem levi_eq_four_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℝ) (x v : E) :
    levi f x v = 4 * PshLines.leviForm f x v := by
  simp only [levi, second, PshLines.leviForm, PshLines.realHessian_eq_fderiv]
  ring

end UniformSkoda.Integration
