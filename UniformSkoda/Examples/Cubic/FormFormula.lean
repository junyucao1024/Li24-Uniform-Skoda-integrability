module

public import UniformSkoda.Examples.Cubic.FormPair

/-!
# Homogeneous formulas for the canonical form of the cubic

Write L(x) for dT ∧ dx. The three expressions on a tuple (x,y,z)
are z L(y) − y L(z), x L(z) − z L(x) and (x L(y) − y L(x))/T.
They scale quadratically, including for a nonconstant common factor.
On the cubic the expressions are proportional to x², y² and z².
-/

public section
noncomputable section

namespace UniformSkoda.Examples.Cubic.Form

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

/-- The form dT ∧ (y dx − x dy). -/
@[expose] def cross (t x y : A) : Two A := y • pair t x - x • pair t y

theorem cross_flip (t x y : A) : cross t x y = -cross t y x := by
  rw [cross, cross, neg_sub]

theorem cross_scale (t c x y : A) : cross t (c * x) (c * y) = c ^ 2 • cross t x y := by
  simp only [cross, pair_mul_right]
  module

theorem pull_cross (φ : A →ₐ[ℂ] B) (t x y : A) :
    pullForm φ 2 (cross t x y) = cross (φ t) (φ x) (φ y) := by
  simp only [cross, map_sub, pullForm_smul, pull_pair]

/-- The three expressions before normalization. In the cubic family
the scalar r is the multiplicative inverse of t. -/
@[expose] def expression (t r : A) (v : Fin 3 → A) (i : Fin 3) : Two A :=
  ![cross t (v 1) (v 2), cross t (v 2) (v 0), r • cross t (v 1) (v 0)] i

theorem pull_expression (φ : A →ₐ[ℂ] B) (t r : A) (v : Fin 3 → A) (i : Fin 3) :
    pullForm φ 2 (expression t r v i) = expression (φ t) (φ r) (φ ∘ v) i := by
  fin_cases i
  · exact pull_cross φ t (v 1) (v 2)
  · exact pull_cross φ t (v 2) (v 0)
  · exact (pullForm_smul φ r (cross t (v 1) (v 0))).trans
      (congrArg (φ r • ·) (pull_cross φ t (v 1) (v 0)))

theorem expression_scale (t r c : A) (v : Fin 3 → A) (i : Fin 3) :
    expression t r (fun k => c * v k) i = c ^ 2 • expression t r v i := by
  fin_cases i <;> simp [expression, cross_scale, smul_comm r (c ^ 2)]

/-- Wedge the derivative of the cubic with dt and cancel the scalar 3. -/
theorem differential {t x y z : A} (h : x ^ 3 + y ^ 3 = t * z ^ 3) :
    x ^ 2 • pair t x + y ^ 2 • pair t y = (t * z ^ 2) • pair t z := by
  have he := congrArg (fun u => pair u t) h
  simp only [pair_add, pair_cube, pair_mul, pair_self, smul_zero, add_zero,
    pair_flip x t, pair_flip y t, pair_flip z t] at he
  apply (three_unit A).smul_left_cancel.mp
  linear_combination (norm := module) -he

/-- Clearing the two homogeneous normalization factors gives an identity
on the cubic, with no assumption that any one coordinate is a unit. -/
theorem expression_relation {t r : A} (hr : t * r = 1) (v : Fin 3 → A)
    (h : v 0 ^ 3 + v 1 ^ 3 = t * v 2 ^ 3) (i j : Fin 3) :
    v i ^ 2 • expression t r v j = v j ^ 2 • expression t r v i := by
  have hd := differential h
  have ht : IsUnit t := ⟨⟨t, r, hr, (mul_comm r t).trans hr⟩, rfl⟩
  have h01 : v 0 ^ 2 • expression t r v 1 = v 1 ^ 2 • expression t r v 0 := by
    simp only [expression, Matrix.cons_val_zero, Matrix.cons_val_one, cross]
    linear_combination (norm := module) h • pair t (v 2) - v 2 • hd
  have h02 : v 0 ^ 2 • expression t r v 2 = v 2 ^ 2 • expression t r v 0 := by
    apply ht.smul_left_cancel.mp
    change t • v 0 ^ 2 • r • cross t (v 1) (v 0) = t • v 2 ^ 2 • cross t (v 1) (v 2)
    rw [smul_comm t (v 0 ^ 2), ← mul_smul t r, hr, one_smul, cross, cross]
    linear_combination (norm := module) h • pair t (v 1) - v 1 • hd
  have h12 : v 1 ^ 2 • expression t r v 2 = v 2 ^ 2 • expression t r v 1 := by
    apply ht.smul_left_cancel.mp
    change t • v 1 ^ 2 • r • cross t (v 1) (v 0) = t • v 2 ^ 2 • cross t (v 2) (v 0)
    rw [smul_comm t (v 1 ^ 2), ← mul_smul t r, hr, one_smul, cross, cross]
    linear_combination (norm := module) v 0 • hd - h • pair t (v 0)
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact h01
    | exact h01.symm
    | exact h02
    | exact h02.symm
    | exact h12
    | exact h12.symm

end UniformSkoda.Examples.Cubic.Form
