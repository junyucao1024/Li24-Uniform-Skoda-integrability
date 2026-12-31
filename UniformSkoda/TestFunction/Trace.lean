module

public import UniformSkoda.TestFunction.Levi
public import UniformSkoda.TestFunction.Profile
import Mathlib.Tactic

/-!
# Tracing the test function along a frame

The frame need not depend continuously on the point. The two numerical
bounds used for an orthonormal frame are a bound on its column lengths
and a bound on the coordinate norm of a single tangent vector.
-/

public section
noncomputable section

open Filter
open scoped Topology

namespace UniformSkoda.TestFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {n : ℕ}

/-- Four times the complex trace of the Levi form in an orthonormal frame. -/
@[expose] def leviTrace (f : E → ℝ) (x : E) (e : Fin n → E) : ℝ :=
  ∑ i, levi f x (e i)

/-- Real squared gradient on the subspace with frame `e`. -/
@[expose] def frameEnergy (f : E → ℝ) (x : E) (e : Fin n → E) : ℝ :=
  ∑ i, energy f x (e i)

theorem frameEnergy_nonneg (f : E → ℝ) (x : E) (e : Fin n → E) :
    0 ≤ frameEnergy f x e :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem leviTrace_congr {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) (e : Fin n → E) :
    leviTrace f x e = leviTrace g x e := by
  simp only [leviTrace, levi_congr h]

theorem leviTrace_comp {f : E → F} {g : F → ℝ} {x : E}
    (hg : ContDiffAt ℝ 2 g (f x)) (hf : ContDiffAt ℂ 2 f x) (e : Fin n → E) :
    leviTrace (g ∘ f) x e = leviTrace g (f x) (fun i => fderiv ℂ f x (e i)) := by
  simp only [leviTrace, levi_comp hg hf]

theorem leviTrace_add {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (e : Fin n → E) :
    leviTrace (f + g) x e = leviTrace f x e + leviTrace g x e := by
  simp only [leviTrace, levi_add hf hg, Finset.sum_add_distrib]

theorem leviTrace_scalar {φ : ℝ → ℝ} {f : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ (f x)) (hf : ContDiffAt ℝ 2 f x) (e : Fin n → E) :
    leviTrace (φ ∘ f) x e = deriv (deriv φ) (f x) * frameEnergy f x e +
      deriv φ (f x) * leviTrace f x e := by
  simp only [leviTrace, frameEnergy, levi_scalar hφ hf, Finset.sum_add_distrib, Finset.mul_sum]

/-- The profile expression is the actual trace of the composed function. -/
theorem leviTrace_phi {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (e : Fin n → E) (C D b T : ℝ) :
    leviTrace (Profile.phi n C D b T ∘ f) x e =
      Profile.traceValue n C D b T (f x) (frameEnergy f x e) (leviTrace f x e) :=
  leviTrace_scalar (Profile.contDiff_phi _ _ _ _ _).contDiffAt hf e

/-- The real differential need not be complex-linear. -/
theorem fderiv_smul (f : E → ℝ) (x v : E) (c : ℂ) :
    fderiv ℝ f x (c • v) = c.re * fderiv ℝ f x v +
      c.im * fderiv ℝ f x (Complex.I • v) := by
  have e : c • v = c.re • v + c.im • (Complex.I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, ← mul_smul, ← add_smul, Complex.re_add_im]
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem sq_fderiv_smul_le (f : E → ℝ) (x v : E) (c : ℂ) :
    (fderiv ℝ f x (c • v)) ^ 2 ≤ ‖c‖ ^ 2 * energy f x v := by
  rw [fderiv_smul, Complex.sq_norm, Complex.normSq_apply, energy]
  nlinarith [sq_nonneg (c.re * fderiv ℝ f x (Complex.I • v) - c.im * fderiv ℝ f x v)]

/-- A single test vector suffices for a lower bound on the full squared
gradient. The coefficients may be complex even for real-valued functions. -/
theorem sq_fderiv_le (f : E → ℝ) (x : E) (e : Fin n → E) (c : Fin n → ℂ) :
    (fderiv ℝ f x (∑ i, c i • e i)) ^ 2 ≤ (∑ i, ‖c i‖ ^ 2) * frameEnergy f x e := by
  rw [map_sum]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => sq_nonneg _) (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun i _ => sq_fderiv_smul_le f x (e i) (c i))

theorem second_le (f : E → ℝ) (x v : E) :
    second f x v ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ ^ 2 := by
  let A := fderiv ℝ (fderiv ℝ f) x
  calc
    _ ≤ ‖A v v‖ := Real.le_norm_self _
    _ ≤ ‖A v‖ * ‖v‖ := (A v).le_opNorm v
    _ ≤ ‖A‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg _)
    _ = _ := by rw [sq, mul_assoc]

/-- An upper bound is needed since the profile is non-increasing. -/
theorem leviTrace_le {f : E → ℝ} {x : E} {e : Fin n → E} {B M : ℝ}
    (hf : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) (he : ∀ i, ‖e i‖ ^ 2 ≤ M) :
    leviTrace f x e ≤ n * (2 * B * M) := by
  have hb : 0 ≤ B := (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)).trans hf
  have h : ∀ v : E, ‖v‖ ^ 2 ≤ M → second f x v ≤ B * M := fun v hv =>
    (second_le f x v).trans (mul_le_mul hf hv (sq_nonneg _) hb)
  have h' : ∀ i, levi f x (e i) ≤ 2 * B * M := by
    intro i
    have hi : ‖Complex.I • e i‖ ^ 2 ≤ M := by simpa [norm_smul] using he i
    rw [levi, two_mul, add_mul]
    exact add_le_add (h _ (he i)) (h _ hi)
  simpa only [leviTrace, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun i => levi f x (e i)) (2 * B * M)
      (fun i _ => h' i)

end UniformSkoda.TestFunction
