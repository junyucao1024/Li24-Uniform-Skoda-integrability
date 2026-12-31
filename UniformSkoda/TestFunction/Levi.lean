module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic

/-!
# The real Hessian and the Levi form

We use the unscaled Laplacian on a complex line. This gives four times
the usual coefficient of the complex Hessian. The factor is fixed and
can be absorbed in the constants of Lemma 2.1.
-/

public section
noncomputable section

open Filter InnerProductSpace
open scoped Topology

namespace UniformSkoda.TestFunction

section Real

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Second directional derivative with constant direction. -/
@[expose] def second (f : E → F) (x v : E) : F := fderiv ℝ (fderiv ℝ f) x v v

theorem second_congr {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (v : E) :
    second f x v = second g x v := by
  unfold second
  rw [(h.fderiv (𝕜 := ℝ)).fderiv_eq]

theorem second_comp {f : E → F} {g : F → G} {x : E}
    (hg : ContDiffAt ℝ 2 g (f x)) (hf : ContDiffAt ℝ 2 f x) (v : E) :
    second (g ∘ f) x v = fderiv ℝ g (f x) (second f x v) +
      second g (f x) (fderiv ℝ f x v) := by
  have eq : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y => ((fderiv ℝ g ∘ f) y).comp (fderiv ℝ f y) := by
    filter_upwards [hf.eventually (by decide), hf.continuousAt.eventually
      (hg.eventually (by decide))] with y hy hgy
    exact fderiv_comp y (hgy.differentiableAt (by decide)) (hy.differentiableAt (by decide))
  have cg := (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have cf := (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hd := (cg.hasFDerivAt.comp x
    (hf.differentiableAt (by decide)).hasFDerivAt).clm_comp cf.hasFDerivAt
  unfold second
  rw [eq.fderiv_eq, hd.fderiv]
  rfl

theorem second_add {f g : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v : E) :
    second (f + g) x v = second f x v + second g x v := by
  have eq : fderiv ℝ (f + g) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with y hy hgy
    exact ((hy.differentiableAt (by decide)).hasFDerivAt.add
      (hgy.differentiableAt (by decide)).hasFDerivAt).fderiv
  have cf := (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have cg := (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  unfold second
  rw [eq.fderiv_eq, (cf.hasFDerivAt.add cg.hasFDerivAt).fderiv]
  rfl

theorem second_affine (A : E →L[ℝ] F) (b : F) (x v : E) :
    second (fun z => b + A z) x v = 0 := by
  have eq : fderiv ℝ (fun z => b + A z) = fun _ => A :=
    funext fun _ => (A.hasFDerivAt.const_add _).fderiv
  simp [second, eq]

theorem second_scalar {φ : ℝ → ℝ} {s : ℝ} (hφ : ContDiffAt ℝ 2 φ s) (d : ℝ) :
    second φ s d = deriv (deriv φ) s * d ^ 2 := by
  have hf := (hφ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hd := (hf.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℝ) s)).hasDerivAt
  change second φ s d = deriv (fun y => fderiv ℝ φ y 1) s * d ^ 2
  rw [hd.deriv]
  have hmap : ∀ A : ℝ →L[ℝ] ℝ, A d = d * A 1 := by
    intro A
    rw [← smul_eq_mul, ← map_smul]
    simp
  unfold second
  rw [hmap, show (fderiv ℝ (fderiv ℝ φ) s d) = d • (fderiv ℝ (fderiv ℝ φ) s 1) by
    rw [← map_smul]; simp]
  simp
  ring

end Real

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Laplacian in the complex direction `v` through `x`. -/
@[expose] def levi (f : E → ℝ) (x v : E) : ℝ :=
  second f x v + second f x (Complex.I • v)

/-- Squared gradient along a complex line, using both orthogonal real directions. -/
@[expose] def energy (f : E → ℝ) (x v : E) : ℝ :=
  (fderiv ℝ f x v) ^ 2 + (fderiv ℝ f x (Complex.I • v)) ^ 2

theorem levi_congr {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) (v : E) :
    levi f x v = levi g x v := by
  rw [levi, levi, second_congr h, second_congr h]

theorem levi_add {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (v : E) :
    levi (f + g) x v = levi f x v + levi g x v := by
  simp only [levi, second_add hf hg]
  ring

theorem levi_scalar {f : E → ℝ} {φ : ℝ → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ (f x)) (hf : ContDiffAt ℝ 2 f x) (v : E) :
    levi (φ ∘ f) x v = deriv (deriv φ) (f x) * energy f x v +
      deriv φ (f x) * levi f x v := by
  have hd := (hφ.differentiableAt (by decide)).hasDerivAt.hasFDerivAt.fderiv
  simp only [levi, energy, second_comp hφ hf, second_scalar hφ, hd,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

theorem second_I {f : E → F} {x : E} (hf : ContDiffAt ℂ 2 f x) (v : E) :
    second f x (Complex.I • v) = -second f x v := by
  have eq (w : E) : second f x w = iteratedFDeriv ℂ 2 f x ![w, w] := by
    change second f x w = ((ContinuousMultilinearMap.restrictScalars ℝ) ∘
      iteratedFDeriv ℂ 2 f) x ![w, w]
    rw [hf.restrictScalars_iteratedFDeriv, iteratedFDeriv_two_apply]
    rfl
  rw [eq, eq, show ![Complex.I • v, Complex.I • v] = fun i => Complex.I • ![v, v] i by
    ext i; fin_cases i <;> rfl,
    (iteratedFDeriv ℂ 2 f x).map_smul_univ (fun _ => Complex.I) ![v, v]]
  simp

/-- Restriction to any holomorphic parametrization, including fibre charts.
The second derivatives of the parametrization cancel in the two directions. -/
theorem levi_comp {f : E → F} {g : F → ℝ} {x : E}
    (hg : ContDiffAt ℝ 2 g (f x)) (hf : ContDiffAt ℂ 2 f x) (v : E) :
    levi (g ∘ f) x v = levi g (f x) (fderiv ℂ f x v) := by
  have hr := (hf.differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ
  simp only [levi, second_comp hg (hf.restrict_scalars ℝ), second_I hf, map_neg,
    hr.fderiv, ContinuousLinearMap.coe_restrictScalars', map_smul]
  ring

theorem levi_line (f : E → ℝ) {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    levi f x v = Laplacian.laplacian (fun z : ℂ => f (x + z • v)) 0 := by
  let l := fun z : ℂ => x + z • v
  have h0 : l 0 = x := by simp [l]
  have hl : ContDiffAt ℂ 2 l 0 := by unfold l; fun_prop
  have hder : fderiv ℂ l 0 1 = v := by
    have h : HasFDerivAt l (ContinuousLinearMap.toSpanSingleton ℂ v) 0 :=
      (ContinuousLinearMap.toSpanSingleton ℂ v).hasFDerivAt.const_add x
    rw [h.fderiv]
    simp
  have eq := levi_comp (f := l) (g := f) (by rwa [h0]) hl 1
  rw [hder, h0] at eq
  rw [← eq, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [levi, iteratedFDeriv_two_apply, smul_eq_mul, mul_one]
  rfl

/-- A nonvanishing analytic factor contributes no curvature. -/
theorem levi_log_norm {h : E → ℂ} {x : E} (ha : AnalyticAt ℂ h x)
    (hx : h x ≠ 0) (v : E) :
    levi (fun y => Real.log ‖h y‖) x v = 0 := by
  have hd : ContDiffAt ℝ 2 (fun y => Real.log ‖h y‖) x :=
    (((show ContDiffAt ℂ 2 h x from ha.contDiffAt).restrict_scalars ℝ).norm ℝ hx).log (norm_ne_zero_iff.mpr hx)
  rw [levi_line _ hd]
  have hl : AnalyticAt ℂ (fun z : ℂ => x + z • v) 0 := by fun_prop
  have ha' : AnalyticAt ℂ (fun z : ℂ => h (x + z • v)) 0 :=
    AnalyticAt.comp (f := fun z : ℂ => x + z • v) (g := h) (by simpa using ha) hl
  exact (ha'.harmonicAt_log_norm (by simpa using hx)).2.self_of_nhds

end UniformSkoda.TestFunction
