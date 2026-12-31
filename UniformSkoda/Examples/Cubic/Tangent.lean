module

public import UniformSkoda.Examples.Cubic.PlaneMetric

/-!
# The tangent line to a smooth cubic at a flex

In the chart x = 1 write the point as (1,y,z). The three minors
of this vector and its derivative are proportional to (1,y²,−tz²).
At z = 0 the derivative of this last projective vector vanishes.
-/

public section
noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open UniformSkoda.TestFunction UniformSkoda.MongeAmpere

namespace UniformSkoda.Examples.Cubic

/-- Local equation of the lift, in any holomorphic fibre parameter. -/
structure OnCubic (t : ℂ) (f : Space 1 → Vec 3) (x : Space 1) : Prop where
  analytic : AnalyticAt ℂ f x
  normalized : ∀ᶠ w in 𝓝 x, f w 0 = 1
  relation : ∀ᶠ w in 𝓝 x, 1 + f w 1 ^ 3 = t * f w 2 ^ 3

/-- Projective dual coordinates up to the constant sign of the last entry. -/
@[expose] def dual (t : ℂ) (f : Space 1 → Vec 3) (x : Space 1) : Vec 3 :=
  ![1, f x 1 ^ 2, t * f x 2 ^ 2]

/-- Minor giving the scalar multiple of the normal vector. -/
@[expose] def minor (f : Space 1 → Vec 3) (x : Space 1) : ℂ :=
  f x 1 * fderiv ℂ f x direction 2 - f x 2 * fderiv ℂ f x direction 1

namespace OnCubic

variable {t : ℂ} {f : Space 1 → Vec 3} {x : Space 1}

theorem eventually (h : OnCubic t f x) : ∀ᶠ w in 𝓝 x, OnCubic t f w := by
  filter_upwards [h.analytic.eventually_analyticAt, eventually_eventually_nhds.mpr h.normalized,
    eventually_eventually_nhds.mpr h.relation] with w hw hn hr
  exact ⟨hw, hn, hr⟩

theorem nonzero (h : OnCubic t f x) : f x ≠ 0 := by
  intro he
  exact one_ne_zero (h.normalized.self_of_nhds.symm.trans (congrFun he 0))

theorem dual_ne_zero (t : ℂ) (f : Space 1 → Vec 3) (x) : dual t f x ≠ 0 :=
  fun he => one_ne_zero (congrFun he 0 : (1 : ℂ) = 0)

private theorem analytic_coord {g : Space 1 → Vec 3} (h : AnalyticAt ℂ g x) (i : Fin 3) :
    AnalyticAt ℂ (fun w => g w i) x :=
  ((ContinuousLinearMap.proj i : Vec 3 →L[ℂ] ℂ).analyticAt _).comp h

theorem analytic_minor (h : OnCubic t f x) : AnalyticAt ℂ (minor f) x := by
  have hd : AnalyticAt ℂ (fun w => fderiv ℂ f w direction) x :=
    ((ContinuousLinearMap.apply ℂ (Vec 3) direction).analyticAt _).comp h.analytic.fderiv
  exact ((analytic_coord h.analytic 1).mul (analytic_coord hd 2)).sub
    ((analytic_coord h.analytic 2).mul (analytic_coord hd 1))

theorem analytic_dual (h : OnCubic t f x) : AnalyticAt ℂ (dual t f) x := by
  apply AnalyticAt.pi (f := fun i w => dual t f w i)
  intro i
  fin_cases i
  · exact analyticAt_const
  · exact (analytic_coord h.analytic 1).fun_pow 2
  · exact analyticAt_const.mul ((analytic_coord h.analytic 2).fun_pow 2)

theorem tangent (h : OnCubic t f x) :
    f x 1 ^ 2 * fderiv ℂ f x direction 1 = t * f x 2 ^ 2 * fderiv ℂ f x direction 2 := by
  have he : (fun w => 1 + f w 1 ^ 3) =ᶠ[𝓝 x] (fun w => t * f w 2 ^ 3) := h.relation
  have ha := h.analytic.differentiableAt
  have hy := differentiableAt_pi.mp ha 1
  have hz := differentiableAt_pi.mp ha 2
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_const_add, fderiv_fun_pow 3 hy, fderiv_const_mul (a := fun w => f w 2 ^ 3) (hz.pow 3),
    fderiv_fun_pow 3 hz, fderiv_apply ha 1, fderiv_apply ha 2] at hd
  have heq := DFunLike.congr_fun hd direction
  change (3 • f x 1 ^ 2) * fderiv ℂ f x direction 1 =
    t * ((3 • f x 2 ^ 2) * fderiv ℂ f x direction 2) at heq
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at heq
  linear_combination heq / 3

theorem tangent_components (h : OnCubic t f x) :
    fderiv ℂ f x direction 1 = -(t * f x 2 ^ 2) * minor f x ∧
    fderiv ℂ f x direction 2 = -(f x 1 ^ 2) * minor f x := by
  unfold minor
  have he := h.relation.self_of_nhds
  constructor
  · linear_combination fderiv ℂ f x direction 1 * he - f x 1 * h.tangent
  · linear_combination fderiv ℂ f x direction 2 * he - f x 2 * h.tangent

/-- The projective tangent map is ramified at the flex. -/
theorem dual_deriv_zero (h : OnCubic t f x) (hz : f x 2 = 0) :
    fderiv ℂ (dual t f) x direction = 0 := by
  have ha := h.analytic.differentiableAt
  have hy := differentiableAt_pi.mp ha 1
  have hw := differentiableAt_pi.mp ha 2
  have hy' := h.tangent_components.1
  rw [hz] at hy'
  have hd (i : Fin 3) :
      fderiv ℂ (dual t f) x direction i = fderiv ℂ (fun w => dual t f w i) x direction := by
    rw [fderiv_apply h.analytic_dual.differentiableAt i]
    rfl
  funext i
  rw [hd]
  fin_cases i
  · change fderiv ℂ (fun _ : Space 1 => (1 : ℂ)) x direction = 0
    simp
  · change fderiv ℂ (fun w => f w 1 ^ 2) x direction = 0
    rw [fderiv_fun_pow _ hy, fderiv_apply ha 1]
    simp [hy']
  · change fderiv ℂ (fun w => t * f w 2 ^ 2) x direction = 0
    rw [fderiv_const_mul (a := fun w => f w 2 ^ 2) (hw.pow 2), fderiv_fun_pow _ hw, fderiv_apply ha 2]
    simp [hz]

end OnCubic

end UniformSkoda.Examples.Cubic
