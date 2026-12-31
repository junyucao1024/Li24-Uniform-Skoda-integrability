module

public import UniformSkoda.Examples.Cubic.FormGeneration
import UniformSkoda.Examples.PointVolume

/-!
# The generating form in the actual affine coordinate rings

In the punctured base every differential is a multiple of dT.
Polynomial induction followed by the patch quotient shows that dT
together with the other two coordinate differentials generates the
absolute module. The differentiated cubic then gives the generator
of the second exterior power.
-/

public section
noncomputable section

open KaehlerDifferential Set
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Cubic

namespace Form

/-- The reciprocal of the coordinate on the punctured base. -/
@[expose] def invT : Base := ↑(isUnit_T.unit⁻¹)

theorem mul_invT : T * invT = 1 := isUnit_T.unit.mul_inv

variable (i : Fin 3)

/-- The base parameter in the chosen chart. -/
@[expose] def patchT : Patch i := patchParameter family.polynomial i T

/-- The reciprocal of the base parameter in the same chart. -/
@[expose] def patchInv : Patch i := patchParameter family.polynomial i invT

theorem patchT_mul_patchInv : patchT i * patchInv i = 1 := by
  change algebraMap Base (Patch i) T * algebraMap Base (Patch i) invT = 1
  rw [← map_mul, mul_invT, map_one]

/-- All differentials of base elements in the chart are multiples of
the pullback of dT. -/
theorem differential_base (z : Base) :
    ∃ c : Patch i, c • D ℂ (Patch i) (patchT i) =
      D ℂ (Patch i) (patchParameter family.polynomial i z) := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Point.differential_laurent z)
  have he := congrArg (KaehlerDifferential.map ℂ ℂ Base (Patch i)) hc
  rw [map_smul, Point.dT, KaehlerDifferential.map_D, KaehlerDifferential.map_D] at he
  refine ⟨algebraMap Base (Patch i) c, ?_⟩
  exact (algebraMap_smul (Patch i) c (D ℂ (Patch i) (patchT i))).trans he

/-- Two coordinates besides the normalized one, together with the
base, suffice for the absolute module of differentials. -/
theorem span_patch (x y : Patch i)
    (h : ∀ j, coord i j = 1 ∨ coord i j = x ∨ coord i j = y) :
    Submodule.span (Patch i) (D ℂ (Patch i) '' {patchT i, x, y}) = ⊤ := by
  let M := Submodule.span (Patch i) (D ℂ (Patch i) '' {patchT i, x, y})
  have hm (a : Patch i) (ha : a ∈ ({patchT i, x, y} : Set (Patch i))) :
      D ℂ (Patch i) a ∈ M := Submodule.subset_span (mem_image_of_mem _ ha)
  have hv (j : Fin 3) : D ℂ (Patch i) (coord i j) ∈ M := by
    rcases h j with hj | hj | hj
    · rw [hj, Derivation.map_one_eq_zero]
      exact M.zero_mem
    · rw [hj]
      exact hm x (by simp)
    · rw [hj]
      exact hm y (by simp)
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation ℂ (Patch i)]
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  obtain ⟨P, rfl⟩ := patchMap_surjective family.polynomial i z
  induction P using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨c, hc⟩ := differential_base i a
    exact hc ▸ M.smul_mem c (hm _ (mem_insert _ _))
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact M.add_mem hP hQ
  | mul_X P j hP =>
    rw [map_mul, Derivation.leibniz]
    exact M.add_mem (M.smul_mem _ (hv j)) (M.smul_mem _ hP)

end Form

open Form

/-- Local expression of the absolute two-form in the normalized patch. -/
@[expose] def patchForm (i : Fin 3) : Two (Patch i) :=
  expression (patchT i) (patchInv i) (coord i) i

/-- In the chart z = 1 this is 3 dx ∧ dy. -/
theorem patchForm_two :
    patchForm 2 = (3 : Patch 2) • pair (coord 2 0) (coord 2 1) := by
  have h := coord_equation 2
  rw [coord_self, one_pow, mul_one] at h
  exact plane_formula h (patchT_mul_patchInv 2)

theorem patchForm_generates (i : Fin 3) :
    Submodule.span (Patch i) {patchForm i} = ⊤ := by
  fin_cases i
  · have h := coord_equation 0
    rw [coord_self, one_pow] at h
    exact generates_cross h (span_patch 0 _ _ (by intro j; fin_cases j <;> simp))
      (Submodule.mem_span_singleton_self _)
  · have h := coord_equation 1
    rw [coord_self, one_pow, add_comm] at h
    apply generates_cross h (span_patch 1 _ _ (by intro j; fin_cases j <;> simp))
    rw [cross_flip]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  · have h := coord_equation 2
    rw [coord_self, one_pow, mul_one] at h
    exact generates_plane h (patchT_mul_patchInv 2)
      (span_patch 2 _ _ (by intro j; fin_cases j <;> simp))

end UniformSkoda.Examples.Cubic
