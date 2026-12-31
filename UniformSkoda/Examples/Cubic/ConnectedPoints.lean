module

public import UniformSkoda.Examples.Cubic.Family
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Complex points of the punctured cubic family

We evaluate the original homogeneous equation and exhibit points where exactly
one coordinate vanishes. A cube root of the reciprocal parameter is chosen
separately on each fibre.
-/

public section
noncomputable section

open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Cubic

theorem parameter_ne_zero (q : ComplexPoint Base) : q T ≠ 0 := (isUnit_T.map q).ne_zero

theorem mem_fibre_iff (q : ComplexPoint Base) (P : Projective.Point 3) :
    P ∈ family.fibre q ↔ P.rep 0 ^ 3 + P.rep 1 ^ 3 = q T * P.rep 2 ^ 3 := by
  change (∀ _ : Fin 1, ComplexPoint.polynomialPoint q P.rep equation = 0) ↔ _
  simp [equation, ComplexPoint.polynomialPoint_X, ComplexPoint.polynomialPoint_C, sub_eq_zero]

theorem mk_mem_fibre (q : ComplexPoint Base) (v : Vec 3) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ family.fibre q ↔ v 0 ^ 3 + v 1 ^ 3 = q T * v 2 ^ 3 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [mem_fibre_iff, ← ha]
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
  rw [mul_left_comm (q T)]
  exact mul_right_inj' (pow_ne_zero 3 a.ne_zero)

theorem lift_equation {q : ComplexPoint Base} {P : Projective.Point 3}
    (hP : P ∈ family.fibre q) {i : Fin 3} (hi : P ∈ patch i) :
    lift i P 0 ^ 3 + lift i P 1 ^ 3 = q T * lift i P 2 ^ 3 := by
  rw [← mk_mem_fibre _ _ (lift_ne_zero hi), mk_lift hi]
  exact hP

/-- The two patches with a nonzero first or second coordinate suffice. -/
theorem patch_cover {q : ComplexPoint Base} {P : Projective.Point 3}
    (hP : P ∈ family.fibre q) : P ∈ patch 0 ∨ P ∈ patch 1 := by
  change P.rep 0 ≠ 0 ∨ P.rep 1 ≠ 0
  by_contra! h
  obtain ⟨hx, hy⟩ := h
  have hz := (mem_fibre_iff _ _).mp hP
  rw [hx, hy] at hz
  have he : P.rep 2 = 0 := by simpa [parameter_ne_zero q] using hz.symm
  exact P.rep_ne_zero (funext fun i => by fin_cases i <;> assumption)

/-- Principal cubic root. Only its restriction to the closed right half-plane
will enter the continuous arcs. -/
@[expose] def thirdRoot (z : ℂ) : ℂ := z ^ (3 : ℂ)⁻¹

@[simp] theorem thirdRoot_cube (z : ℂ) : thirdRoot z ^ 3 = z := by
  simp [thirdRoot]

@[simp] theorem thirdRoot_zero : thirdRoot 0 = 0 := by
  simpa only [pow_eq_zero_iff (by decide : 3 ≠ 0)] using thirdRoot_cube 0

@[simp] theorem thirdRoot_one : thirdRoot 1 = 1 := by simp [thirdRoot]

theorem thirdRoot_ne_zero {z : ℂ} (hz : z ≠ 0) : thirdRoot z ≠ 0 := by
  intro h
  exact hz (by simpa [h] using (thirdRoot_cube z).symm)

/-- A scalar putting a *single* nonzero fibre into Fermat form. -/
@[expose] def scale (q : ComplexPoint Base) : ℂ := thirdRoot (q T)⁻¹

theorem scale_ne_zero (q : ComplexPoint Base) : scale q ≠ 0 :=
  thirdRoot_ne_zero (inv_ne_zero (parameter_ne_zero q))

@[simp] theorem scale_cube (q : ComplexPoint Base) : q T * scale q ^ 3 = 1 := by
  rw [scale, thirdRoot_cube, mul_inv_cancel₀ (parameter_ne_zero q)]

theorem exists_zero_x (q : ComplexPoint Base) :
    ∃ P ∈ family.fibre q, P ∉ patch 0 ∧ P ∈ patch 1 ∧ P ∈ patch 2 := by
  let v : Vec 3 := ![0, 1, scale q]
  have hv : v ≠ 0 := fun he => one_ne_zero (congrFun he 1 : (1 : ℂ) = 0)
  exact ⟨Projectivization.mk ℂ v hv, (mk_mem_fibre q v hv).mpr (by simp [v]),
    fun h => (mk_mem_patch_iff _ _ _).mp h rfl, (mk_mem_patch_iff _ _ _).mpr one_ne_zero,
    (mk_mem_patch_iff _ _ _).mpr (scale_ne_zero q)⟩

theorem exists_zero_y (q : ComplexPoint Base) :
    ∃ P ∈ family.fibre q, P ∈ patch 0 ∧ P ∉ patch 1 ∧ P ∈ patch 2 := by
  let v : Vec 3 := ![1, 0, scale q]
  have hv : v ≠ 0 := fun he => one_ne_zero (congrFun he 0 : (1 : ℂ) = 0)
  exact ⟨Projectivization.mk ℂ v hv, (mk_mem_fibre q v hv).mpr (by simp [v]),
    (mk_mem_patch_iff _ _ _).mpr one_ne_zero, fun h => (mk_mem_patch_iff _ _ _).mp h rfl,
    (mk_mem_patch_iff _ _ _).mpr (scale_ne_zero q)⟩

theorem exists_zero_z (q : ComplexPoint Base) :
    ∃ P ∈ family.fibre q, P ∈ patch 0 ∧ P ∈ patch 1 ∧ P ∉ patch 2 := by
  let v : Vec 3 := ![1, -1, 0]
  have hv : v ≠ 0 := fun he => one_ne_zero (congrFun he 0 : (1 : ℂ) = 0)
  exact ⟨Projectivization.mk ℂ v hv, (mk_mem_fibre q v hv).mpr (by norm_num [v]),
    (mk_mem_patch_iff _ _ _).mpr one_ne_zero,
    (mk_mem_patch_iff _ _ _).mpr (neg_ne_zero.mpr one_ne_zero),
    fun h => (mk_mem_patch_iff _ _ _).mp h rfl⟩

theorem exists_in_patch (q : ComplexPoint Base) : ∃ P ∈ family.fibre q, P ∈ patch 0 := by
  obtain ⟨P, hP, hx, _⟩ := exists_zero_y q
  exact ⟨P, hP, hx⟩

theorem exists_outside_patch (q : ComplexPoint Base) :
    ∃ P ∈ family.fibre q, P ∉ patch 0 := by
  obtain ⟨P, hP, hx, _⟩ := exists_zero_x q
  exact ⟨P, hP, hx⟩

end UniformSkoda.Examples.Cubic
