module

public import UniformSkoda.TestFunction.Tangent
import Mathlib.Tactic

/-!
# Logarithmic derivative along a pair of branches

In adapted coordinates `h = |zᵢ|² exp(g)`. On the complement of the
divisor, the curvature is exactly that of `g`. For the differential on
the tangent vector we retain the main term 2.
-/

public section
noncomputable section

open Filter InnerProductSpace
open scoped Topology

namespace UniformSkoda.TestFunction

variable {p q n : ℕ} {x : Ambient p q} {i j : Branch p}

/-- Singular part of the logarithm of a defining function. -/
@[expose] def logSquare (i : Branch p) (x : Ambient p q) : ℝ := Real.log (‖x.1 i‖ ^ 2)

theorem contDiffAt_logSquare (hi : x.1 i ≠ 0) :
    ContDiffAt ℝ 2 (logSquare i) x := by
  have he : ContDiffAt ℝ 2 (fun w : Ambient p q => w.1 i) x := by fun_prop
  exact (he.norm_sq ℝ).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hi))

theorem levi_logSquare (hi : x.1 i ≠ 0) (v : Ambient p q) :
    levi (logSquare i) x v = 0 := by
  let f := fun w : Ambient p q => Real.log ‖w.1 i‖
  have h : (logSquare i : Ambient p q → ℝ) = f + f := by
    ext w
    simp [logSquare, Real.log_pow, f, two_mul]
  have he : ContDiffAt ℝ 2 (fun w : Ambient p q => w.1 i) x := by fun_prop
  have hf : ContDiffAt ℝ 2 f x := (he.norm ℝ hi).log (norm_ne_zero_iff.mpr hi)
  let A : Ambient p q →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst _ _ _)
  have hz : levi f x v = 0 := levi_log_norm (h := A) (A.analyticAt x) hi v
  rw [h, levi_add hf hf, hz, zero_add]

/-- The derivative in the real part of the rescaling direction is 2. -/
theorem fderiv_logSquare (hi : x.1 i ≠ 0) (hij : i ≠ j) :
    fderiv ℝ (logSquare i) x (pairVector x i j) = 2 := by
  let A : Ambient p q →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst _ _ _)
  have hv : A (pairVector x i j) = A x := pairVector_fst hij
  have hn : ‖A x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hi)
  have hd := (A.hasFDerivAt (x := x)).norm_sq.log hn
  change fderiv ℝ (fun w => Real.log (‖A w‖ ^ 2)) x _ = _
  rw [hd.fderiv]
  have hn' : ‖A x‖ ≠ 0 := norm_ne_zero_iff.mpr hi
  simp [hv]
  field_simp

variable {h g : Ambient p q → ℝ}

theorem log_factor_eventually (hi : x.1 i ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, h y = ‖y.1 i‖ ^ 2 * Real.exp (g y)) :
    Real.log ∘ h =ᶠ[𝓝 x] logSquare i + g := by
  have hn := (show ContinuousAt (fun w : Ambient p q => w.1 i) x by fun_prop).eventually_ne hi
  filter_upwards [he, hn] with y hy hy'
  simp only [Function.comp_apply, hy, Real.log_mul
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hy')) (Real.exp_pos _).ne', Real.log_exp,
    Pi.add_apply, logSquare]

theorem contDiffAt_log_factor (hi : x.1 i ≠ 0) (hg : ContDiffAt ℝ 2 g x)
    (he : ∀ᶠ y in 𝓝 x, h y = ‖y.1 i‖ ^ 2 * Real.exp (g y)) :
    ContDiffAt ℝ 2 (Real.log ∘ h) x :=
  ((contDiffAt_logSquare hi).add hg).congr_of_eventuallyEq (log_factor_eventually hi he)

theorem leviTrace_log_factor (hi : x.1 i ≠ 0) (hg : ContDiffAt ℝ 2 g x)
    (he : ∀ᶠ y in 𝓝 x, h y = ‖y.1 i‖ ^ 2 * Real.exp (g y)) (e : Fin n → Ambient p q) :
    leviTrace (Real.log ∘ h) x e = leviTrace g x e := by
  rw [leviTrace_congr (log_factor_eventually hi he), leviTrace_add (contDiffAt_logSquare hi) hg]
  simp [leviTrace, levi_logSquare hi]

theorem fderiv_log_factor (hi : x.1 i ≠ 0) (hg : ContDiffAt ℝ 2 g x)
    (he : ∀ᶠ y in 𝓝 x, h y = ‖y.1 i‖ ^ 2 * Real.exp (g y)) (hij : i ≠ j) :
    fderiv ℝ (Real.log ∘ h) x (pairVector x i j) = 2 + fderiv ℝ g x (pairVector x i j) := by
  have h₁ := ((contDiffAt_logSquare hi).differentiableAt (by decide)).hasFDerivAt
  have h₂ := (hg.differentiableAt (by decide)).hasFDerivAt
  rw [(log_factor_eventually hi he).fderiv_eq, (h₁.add h₂).fderiv]
  change fderiv ℝ (logSquare i) x (pairVector x i j) + _ = _
  rw [fderiv_logSquare hi hij]
  rfl

theorem one_le_fderiv_log_factor (hi : x.1 i ≠ 0) (hg : ContDiffAt ℝ 2 g x)
    (he : ∀ᶠ y in 𝓝 x, h y = ‖y.1 i‖ ^ 2 * Real.exp (g y)) (hij : i ≠ j)
    (hs : ‖fderiv ℝ g x‖ * ‖pairVector x i j‖ ≤ 1) :
    1 ≤ fderiv ℝ (Real.log ∘ h) x (pairVector x i j) := by
  rw [fderiv_log_factor hi hg he hij]
  have hb := ((fderiv ℝ g x).le_opNorm (pairVector x i j)).trans hs
  rw [Real.norm_eq_abs, abs_le] at hb
  linarith [hb.1]

end UniformSkoda.TestFunction
