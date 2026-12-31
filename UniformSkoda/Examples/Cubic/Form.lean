module

public import UniformSkoda.Examples.Cubic.FormPatch

/-!
# A canonical trivialization on the family of plane cubics

On a common chart the equations for the minors identify the second
tuple with an invertible multiple of the first. The square from changing
representatives cancels the square from changing the chosen expression.
This proves equality in the exterior power over the actual overlap ring.
-/

public section
noncomputable section

open MvPolynomial Set
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Cubic

namespace Form

variable (i j : Fin 3)

/-- In the patch normalized at i, the j-th homogeneous expression
is the square of the j-th coordinate times the local generator. -/
theorem expression_on_patch :
    expression (patchT i) (patchInv i) (coord i) j = coord i j ^ 2 • patchForm i := by
  have h := expression_relation (patchT_mul_patchInv i) (coord i) (coord_equation i) i j
  rw [coord_self, one_pow, one_smul] at h
  exact h

/-- Either of the two coordinate tuples over the common ring. -/
@[expose] def blockCoord (b : Bool) : Fin 3 → Overlap.Ring family.polynomial i j :=
  Overlap.incl family.polynomial i j b ∘ coord (Overlap.idx i j b)

theorem blockCoord_X (b : Bool) (k : Fin 3) :
    blockCoord i j b k = Overlap.proj family.polynomial i j (X (b, k)) := by
  rw [blockCoord, Function.comp_apply, coord, Overlap.incl_patchMap, Overlap.block_X]

theorem blockCoord_self (b : Bool) :
    blockCoord i j b (Overlap.idx i j b) = 1 := by
  rw [blockCoord, Function.comp_apply, coord_self, map_one]

/-- The minors and the first normalization determine the second tuple
as a common scalar multiple of the first. -/
theorem blockCoord_scale :
    blockCoord i j true = fun k => blockCoord i j true i * blockCoord i j false k := by
  funext k
  have hm : Overlap.proj family.polynomial i j (Overlap.minor (i, k)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (mem_range_self _)))
  simp only [Overlap.minor, map_sub, map_mul, sub_eq_zero, ← blockCoord_X] at hm
  rw [show blockCoord i j false i = 1 from blockCoord_self i j false, one_mul, mul_comm] at hm
  exact hm

theorem blockCoord_unit : blockCoord i j true i * blockCoord i j false j = 1 := by
  have hj : blockCoord i j true j = 1 := blockCoord_self i j true
  exact (congrFun (blockCoord_scale i j) j).symm.trans hj

/-- Restriction of any of the three expressions to one block of the
overlap ring. Both blocks have exactly the same base coordinate. -/
theorem restrict_expression (b : Bool) (k : Fin 3) :
    pullForm (Overlap.incl family.polynomial i j b) 2
      (expression (patchT (Overlap.idx i j b)) (patchInv (Overlap.idx i j b))
        (coord (Overlap.idx i j b)) k) =
    expression (Overlap.base family.polynomial i j T)
      (Overlap.base family.polynomial i j invT) (blockCoord i j b) k := by
  rw [pull_expression, patchT, patchInv, Overlap.incl_base, Overlap.incl_base]
  rfl

private theorem cancel_squares {A : Type*} [CommRing A] [Algebra ℂ A]
    {x y : A} (h : x * y = 1) (ω : Two A) : x ^ 2 • y ^ 2 • ω = ω := by
  rw [← mul_smul, ← mul_pow, h, one_pow, one_smul]

end Form

open Form

/-- Equality of the two local forms as algebraic sections on the whole
overlap, including where an unnormalized coordinate vanishes. -/
theorem patchForm_overlap (i j : Fin 3) :
    pullForm (Overlap.incl family.polynomial i j false) 2 (patchForm i) =
      pullForm (Overlap.incl family.polynomial i j true) 2 (patchForm j) := by
  have h := restrict_expression i j false j
  rw [expression_on_patch (Overlap.idx i j false) j, pullForm_smul, map_pow] at h
  symm
  refine (restrict_expression i j true j).trans ?_
  rw [blockCoord_scale, expression_scale, ← h]
  exact cancel_squares (blockCoord_unit i j) _

/-- A trivializing section of the absolute canonical bundle of the
punctured cubic family x³ + y³ = T z³, in the sense of Li §1, (2). -/
@[expose] def volumeForm : family.Trivialization 2 where
  form := patchForm
  generates := patchForm_generates
  overlap := patchForm_overlap

end UniformSkoda.Examples.Cubic
