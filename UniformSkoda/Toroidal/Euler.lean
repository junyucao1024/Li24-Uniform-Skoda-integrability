module

public import UniformSkoda.Toroidal.Fibre
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rank of the monomial part of the modification

Lift the Euler fields of the old coordinates. These lifts are tangent
to every new boundary hyperplane, including at their intersections.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

variable {r M : ℕ} {w : Weight r}

namespace Cells

variable (D : Cells w M) (s : D.tops)

theorem finrank : Module.finrank ℂ (D.Affine s) = Module.finrank ℂ (Tuple r) := by
  rw [Module.finrank_pi,Module.finrank_pi,← Module.finrank_eq_card_basis (D.basis s)]
  exact Module.finrank_pi ℤ

@[fun_prop] theorem analytic_mono (a : Word r) (y : D.Affine s) :
    AnalyticAt ℂ (D.mono s a) y := by
  apply ContDiffAt.analyticAt; unfold mono; fun_prop

@[fun_prop] theorem analytic_project (y : D.Affine s) : AnalyticAt ℂ (D.project s) y := by
  apply ContDiffAt.analyticAt; unfold project mono; fun_prop

@[fun_prop] theorem analytic_parameter (y : D.Affine s) : AnalyticAt ℂ (D.parameter s) y :=
  D.analytic_mono s _ y

@[expose] def exponent (j : Idx r) (i : s.val) : ℤ :=
  D.dual s i (w.dilate M (axis j))

theorem exponent_sum (j k : Idx r) :
    (∑ i : s.val, ((i.val k).toNat : ℂ) * (D.exponent s j i : ℂ)) =
      (M : ℂ) * (if k = j then 1 else 0) := by
  have h := congrArg (w.old M k) (D.decompose s (w.dilate M (axis j)))
  rw [map_sum,Weight.old_apply,Weight.expand_dilate,Pi.smul_apply,smul_eq_mul,axis_apply] at h
  apply_fun Int.cast (R := ℂ) at h
  push_cast at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Weight.old_apply,expand_lifted,smul_eq_mul,Int.cast_mul,exponent,mul_comm]
  rw [← Int.cast_natCast,Int.toNat_of_nonneg ((D.level s _ i.property).1 k)]

@[expose] def flow (j : Idx r) (y : D.Affine s) (t : ℂ) : D.Affine s :=
  fun i => y i * Complex.exp (D.exponent s j i * t)

@[simp] theorem flow_zero (j : Idx r) (y : D.Affine s) : D.flow s j y 0 = y := by
  ext i; simp [flow]

theorem project_flow (j : Idx r) (y : D.Affine s) (t : ℂ) (k : Idx r) :
    D.project s (D.flow s j y t) k = D.project s y k *
      Complex.exp ((M : ℂ) * (if k = j then 1 else 0) * t) := by
  rw [project_apply,project_apply,← D.exponent_sum s j k,Finset.sum_mul,Complex.exp_sum,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [flow,mul_pow,← Complex.exp_natCast_mul,mul_assoc]

@[expose] def euler (j : Idx r) (y : D.Affine s) : D.Affine s :=
  fun i => y i * D.exponent s j i

theorem fderiv_euler (j : Idx r) (y : D.Affine s) (k : Idx r) :
    fderiv ℂ (D.project s) y (D.euler s j y) k =
      D.project s y k * ((M : ℂ) * (if k = j then 1 else 0)) := by
  have h : HasDerivAt (D.flow s j y) (D.euler s j y) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [flow,euler] using (((hasDerivAt_id' (0 : ℂ)).const_mul
      (D.exponent s j i : ℂ)).cexp.const_mul (y i))
  have hd := (D.analytic_project s (D.flow s j y 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 h
  rw [flow_zero] at hd
  have hk := hasDerivAt_pi.mp hd k
  simp only [Function.comp_apply,D.project_flow s] at hk
  exact hk.unique (by
    simpa using (((hasDerivAt_id' (0 : ℂ)).const_mul
      ((M : ℂ) * if k = j then 1 else 0)).cexp.const_mul (D.project s y k)))

/-- The nonzero equations can be varied freely without moving any
vanishing coordinate. -/
theorem tangent_lift (y : D.Affine s) (v : Tuple r) (hv : ∀ j, D.project s y j = 0 → v j = 0) :
    ∃ b, (∀ i, y i = 0 → b i = 0) ∧ fderiv ℂ (D.project s) y b = v := by
  let a := fun j => v j / (D.project s y j * M)
  refine ⟨∑ j, a j • D.euler s j y,?_,?_⟩
  · intro i hi
    simp [Finset.sum_apply,euler,hi]
  ext k
  rw [map_sum,Finset.sum_apply,Fintype.sum_eq_single k]
  · rw [map_smul,Pi.smul_apply,D.fderiv_euler,ite_eq_left rfl,mul_one,smul_eq_mul]
    by_cases h : D.project s y k = 0
    · simp [a,h,hv k h]
    exact div_mul_cancel₀ _ (mul_ne_zero h (by exact_mod_cast D.pos.ne'))
  intro j hj
  rw [map_smul,Pi.smul_apply,D.fderiv_euler,ite_eq_right hj.symm]
  simp

end Cells

end UniformSkoda.Toroidal
