module

public import UniformSkoda.Examples.Cubic.Family

/-!
# Infinitesimal lifting on the cubic patches

A positive-dimensional example for Li, Theorem 1.3. On a normalized
patch of the punctured cubic, the equation in the two remaining
coordinates is `A + B x³ + C y³ = 0` with `A` invertible. Over a
square-zero extension, correct any lift of the two coordinates by
multiplication by `1 + (A + B x³ + C y³)/(3 A)`. This proves the
infinitesimal lifting criterion for algebraic smoothness on every patch.
-/

public section
noncomputable section

open MvPolynomial
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Cubic

namespace Presentation

/-- The two free coordinates in cyclic order after the normalized one. -/
def nextIndex : Fin 3 → Fin 3 := ![1, 2, 0]

/-- Last coordinate in the same cyclic order. -/
def lastIndex : Fin 3 → Fin 3 := ![2, 0, 1]

/-- Coefficients of the homogeneous cubic in the punctured base. -/
def weight : Fin 3 → Base := ![1, 1, -T]

theorem isUnit_weight (i : Fin 3) : IsUnit (weight i) := by
  fin_cases i
  · exact isUnit_one
  · exact isUnit_one
  · exact isUnit_T.neg

theorem indices (i j : Fin 3) : j = i ∨ j = nextIndex i ∨ j = lastIndex i := by
  decide +revert

/-- First free coordinate of the normalized patch. -/
abbrev x (i : Fin 3) : Patch i := coord i (nextIndex i)

/-- Second free coordinate of the normalized patch. -/
abbrev y (i : Fin 3) : Patch i := coord i (lastIndex i)

variable (B : Type*) [CommRing B] [Algebra Base B]

/-- The coefficient of the corresponding cube in any base algebra. -/
abbrev coeff (i : Fin 3) : B := algebraMap Base B (weight i)

theorem isUnit_coeff (i : Fin 3) : IsUnit (coeff B i) :=
  (isUnit_weight i).map _

theorem isUnit_three : IsUnit (3 : B) := by
  have hu : IsUnit (3 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have h := (hu.map (algebraMap ℂ Base)).map (algebraMap Base B)
  rw [_root_.map_ofNat, _root_.map_ofNat] at h
  exact h

variable {B}

theorem eval_cyclic (i : Fin 3) (v : Fin 3 → B) :
    aeval v equation =
      coeff B i * v i ^ 3 + coeff B (nextIndex i) * v (nextIndex i) ^ 3 +
        coeff B (lastIndex i) * v (lastIndex i) ^ 3 := by
  rw [equation, map_sub, map_add, map_mul, map_pow, map_pow, map_pow, aeval_C,
    aeval_X, aeval_X, aeval_X]
  fin_cases i <;> simp [coeff, weight, nextIndex, lastIndex] <;> ring

theorem cubic (i : Fin 3) :
    coeff (Patch i) i + coeff (Patch i) (nextIndex i) * x i ^ 3 +
      coeff (Patch i) (lastIndex i) * y i ^ 3 = 0 := by
  have h : aeval (coord i) equation = 0 := by
    rw [equation, map_sub, map_add, map_mul, map_pow, map_pow, map_pow, aeval_C,
      aeval_X, aeval_X, aeval_X, coord_equation, sub_self]
  simpa only [eval_cyclic i, coord_self, one_pow, mul_one] using h

/-- A point of a patch over any base algebra is determined by the two
free coordinates. -/
theorem patch_ext {i : Fin 3} {f g : Patch i →ₐ[Base] B}
    (hx : f (x i) = g (x i)) (hy : f (y i) = g (y i)) : f = g := by
  refine Ideal.Quotient.algHom_ext Base (MvPolynomial.algHom_ext fun j => ?_)
  change f (coord i j) = g (coord i j)
  rcases indices i j with rfl | rfl | rfl
  · rw [coord_self, map_one, map_one]
  · exact hx
  · exact hy

private def coords (i : Fin 3) (u v : B) (j : Fin 3) : B :=
  if j = i then 1 else if j = nextIndex i then u else v

omit [Algebra Base B] in
private theorem coords_self (i : Fin 3) (u v : B) : coords i u v i = 1 := ite_eq_left rfl

omit [Algebra Base B] in
private theorem coords_next (i : Fin 3) (u v : B) : coords i u v (nextIndex i) = u := by
  rw [coords, ite_eq_right (show nextIndex i ≠ i by decide +revert), ite_eq_left rfl]

omit [Algebra Base B] in
private theorem coords_last (i : Fin 3) (u v : B) : coords i u v (lastIndex i) = v := by
  rw [coords, ite_eq_right (show lastIndex i ≠ i by decide +revert),
    ite_eq_right (show lastIndex i ≠ nextIndex i by decide +revert)]

variable (i : Fin 3) (u v : B)
    (h : coeff B i + coeff B (nextIndex i) * u ^ 3 + coeff B (lastIndex i) * v ^ 3 = 0)

include h in
private theorem relation_zero :
    ∀ F ∈ patchIdeal family.polynomial i, aeval (coords i u v) F = 0 := by
  change patchIdeal family.polynomial i ≤ RingHom.ker (aeval (coords i u v) :
    MvPolynomial (Fin 3) Base →ₐ[Base] B).toRingHom
  apply Ideal.span_le.mpr
  intro F hF
  change aeval (coords i u v) F = 0
  rcases hF with ⟨j, rfl⟩ | rfl
  · change aeval (coords i u v) equation = 0
    rw [eval_cyclic i, coords_self, coords_next, coords_last, one_pow, mul_one]
    exact h
  · rw [map_sub, aeval_X, coords_self, map_one, sub_self]

/-- The patch point of coordinates `u,v` satisfying its equation. -/
def atPair : Patch i →ₐ[Base] B :=
  Ideal.Quotient.liftₐ _ (aeval (coords i u v)) (relation_zero i u v h)

private theorem atPair_coord (j : Fin 3) : atPair i u v h (coord i j) = coords i u v j := by
  have he := DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (patchIdeal family.polynomial i)
    (aeval (coords i u v)) (relation_zero i u v h)) (X j)
  exact he.trans (aeval_X _ _)

@[simp] theorem atPair_x : atPair i u v h (x i) = u :=
  (atPair_coord i u v h _).trans (coords_next i u v)

@[simp] theorem atPair_y : atPair i u v h (y i) = v :=
  (atPair_coord i u v h _).trans (coords_last i u v)

omit [Algebra Base B] in
private theorem correct (I : Ideal B) (hI : I ^ 2 = ⊥) (a b c u v : B)
    (ha : IsUnit (3 * a)) (he : a + b * u ^ 3 + c * v ^ 3 ∈ I) :
    ∃ r ∈ I, a + b * (u * (1 + r)) ^ 3 + c * (v * (1 + r)) ^ 3 = 0 := by
  obtain ⟨d, hd⟩ := ha.exists_right_inv
  let r := (a + b * u ^ 3 + c * v ^ 3) * d
  have hr : r ∈ I := I.mul_mem_right d he
  have h2 : r * r = 0 := by
    have hm := Ideal.mul_mem_mul hr hr
    rwa [← pow_two, hI, Ideal.mem_bot] at hm
  have he' : a + b * u ^ 3 + c * v ^ 3 = 3 * a * r := by
    unfold r
    rw [mul_left_comm, hd, mul_one]
  have hc : (1 + r) ^ 3 = 1 + 3 * r := by linear_combination (r + 3) * h2
  refine ⟨r, hr, ?_⟩
  rw [mul_pow u, mul_pow v, hc]
  linear_combination (1 + 3 * r) * he' + (9 * a) * h2

/-- Lift the two free coordinates simultaneously over every square-zero
extension of base algebras. -/
theorem lift_pair (I : Ideal B) (hI : I ^ 2 = ⊥) (f : Patch i →ₐ[Base] B ⧸ I) :
    ∃ g : Patch i →ₐ[Base] B, (Ideal.Quotient.mkₐ Base I).comp g = f := by
  let q := Ideal.Quotient.mkₐ Base I
  obtain ⟨u, hu⟩ := Ideal.Quotient.mkₐ_surjective Base I (f (x i))
  obtain ⟨v, hv⟩ := Ideal.Quotient.mkₐ_surjective Base I (f (y i))
  have he : coeff B i + coeff B (nextIndex i) * u ^ 3 + coeff B (lastIndex i) * v ^ 3 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q _ = 0
    have hf := congrArg f (cubic i)
    simp only [coeff, map_add, map_mul, map_pow, AlgHom.commutes, map_zero] at hf
    simpa only [q, coeff, map_add, map_mul, map_pow, AlgHom.commutes, hu, hv] using hf
  obtain ⟨r, hr, hzero⟩ := correct I hI _ _ _ _ _
    ((isUnit_three B).mul (isUnit_coeff B i)) he
  have hq : q r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
  refine ⟨atPair i _ _ hzero, patch_ext ?_ ?_⟩
  · rw [AlgHom.comp_apply, atPair_x, map_mul, map_add, map_one, hq, add_zero, mul_one, hu]
  · rw [AlgHom.comp_apply, atPair_y, map_mul, map_add, map_one, hq, add_zero, mul_one, hv]

end Presentation

/-- The normalized patch is a quotient by finitely many equations. -/
theorem finitePresentation (i : Fin 3) : Algebra.FinitePresentation Base (Patch i) :=
  Algebra.FinitePresentation.quotient (Submodule.fg_span
    ((Set.finite_range family.polynomial).union (Set.finite_singleton (X i - 1))))

/-- Algebraic smoothness of the actual affine patch over the punctured base. -/
theorem smooth (i : Fin 3) : Algebra.Smooth Base (Patch i) := by
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_, finitePresentation i⟩
  intro B _ _ I hI f
  exact Presentation.lift_pair i I hI f

end UniformSkoda.Examples.Cubic
