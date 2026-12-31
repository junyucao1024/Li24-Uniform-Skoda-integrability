module

public import UniformSkoda.Examples.Cubic.SmoothLift

/-!
# Relative differentials of the punctured cubic

For the smooth family in Li, Theorem 1.3, we compute the relative
differential module on each normalized patch. The vector with
components `C y²` and `-B x²` defines a derivation by evaluation in
the dual numbers. It pairs with `x dy - y dx` to give the unit `A`.
Differentiating the cubic proves that this form generates the module.
-/

public section
noncomputable section

open MvPolynomial KaehlerDifferential
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Cubic.Presentation

variable (i : Fin 3)

private abbrev Dual := TrivSqZeroExt (Patch i) (Patch i)

private def tx : Dual i :=
  (x i, coeff (Patch i) (lastIndex i) * y i ^ 2)

private def ty : Dual i :=
  (y i, -(coeff (Patch i) (nextIndex i) * x i ^ 2))

private theorem dual_cubic :
    coeff (Dual i) i + coeff (Dual i) (nextIndex i) * tx i ^ 3 +
      coeff (Dual i) (lastIndex i) * ty i ^ 3 = 0 := by
  have htx : (tx i).fst = x i := rfl
  have hty : (ty i).fst = y i := rfl
  have htx' : (tx i).snd = coeff (Patch i) (lastIndex i) * y i ^ 2 := rfl
  have hty' : (ty i).snd = -(coeff (Patch i) (nextIndex i) * x i ^ 2) := rfl
  apply TrivSqZeroExt.ext
  · simp only [coeff, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_zero]
    rw [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_pow, htx, hty]
    exact cubic i
  · simp only [coeff, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_zero, smul_zero]
    rw [TrivSqZeroExt.snd_pow, TrivSqZeroExt.snd_pow, htx, hty, htx', hty']
    simp only [smul_eq_mul, nsmul_eq_mul, coeff]
    norm_num
    ring

private def tangent : Patch i →ₐ[Base] Dual i := atPair i _ _ (dual_cubic i)

private theorem fst_tangent (u : Patch i) : (tangent i u).fst = u := by
  have he : (TrivSqZeroExt.fstHom Base (Patch i) (Patch i)).comp (tangent i) =
      AlgHom.id Base (Patch i) := by
    apply patch_ext
    · rw [AlgHom.comp_apply, tangent, atPair_x]
      rfl
    · rw [AlgHom.comp_apply, tangent, atPair_y]
      rfl
  exact DFunLike.congr_fun he u

/-- Tangent derivation whose components are the two signed partial
derivatives divided by three. -/
def vector : Derivation Base (Patch i) (Patch i) := by
  let L := ((TrivSqZeroExt.sndHom (Patch i) (Patch i)).restrictScalars Base).comp
    (tangent i).toLinearMap
  refine Derivation.mk' L ?_
  intro u v
  change (tangent i (u * v)).snd = u • (tangent i v).snd + v • (tangent i u).snd
  rw [map_mul, TrivSqZeroExt.snd_mul, fst_tangent, fst_tangent, op_smul_eq_smul]

theorem vector_x : vector i (x i) = coeff (Patch i) (lastIndex i) * y i ^ 2 := by
  change (tangent i (x i)).snd = _
  rw [tangent, atPair_x]
  rfl

theorem vector_y : vector i (y i) = -(coeff (Patch i) (nextIndex i) * x i ^ 2) := by
  change (tangent i (y i)).snd = _
  rw [tangent, atPair_y]
  rfl

/-- A relative one-form on a normalized affine chart. -/
def form : Ω[Patch i⁄Base] :=
  x i • D Base (Patch i) (y i) - y i • D Base (Patch i) (x i)

theorem vector_form : (vector i).liftKaehlerDifferential (form i) = coeff (Patch i) i := by
  rw [form, map_sub, map_smul, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D, vector_y, vector_x, smul_eq_mul, smul_eq_mul]
  linear_combination -(cubic i)

private abbrev dx := D Base (Patch i) (x i)
private abbrev dy := D Base (Patch i) (y i)

private theorem relation :
    (coeff (Patch i) (nextIndex i) * x i ^ 2) • dx i +
    (coeff (Patch i) (lastIndex i) * y i ^ 2) • dy i = 0 := by
  apply (isUnit_three (Patch i)).smul_eq_zero.mp
  have hd := congrArg (D Base (Patch i)) (cubic i)
  simp only [coeff, map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_zero, add_zero, zero_add, map_zero] at hd
  change _ • (_ • D Base (Patch i) (x i) + _ • D Base (Patch i) (y i)) = 0
  rw [smul_add, mul_smul, mul_smul, smul_comm (3 : Patch i) (coeff _ (nextIndex i)),
    smul_comm (3 : Patch i) (coeff _ (lastIndex i))]
  simpa only [← Nat.cast_smul_eq_nsmul (Patch i)] using! hd

private theorem pair_aux {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    {a b c x y : A} {dx dy : M} (he : a + b * x ^ 3 + c * y ^ 3 = 0)
    (hd : (b * x ^ 2) • dx + (c * y ^ 2) • dy = 0) :
    (c * y ^ 2) • (x • dy - y • dx) = a • dx ∧
      (-(b * x ^ 2)) • (x • dy - y • dx) = a • dy := by
  constructor
  · linear_combination (norm := module) x • hd - he • dx
  · linear_combination (norm := module) y • hd - he • dy

private theorem pair_x : vector i (x i) • form i = coeff (Patch i) i • dx i := by
  rw [vector_x]
  exact (pair_aux (cubic i) (relation i)).1

private theorem pair_y : vector i (y i) • form i = coeff (Patch i) i • dy i := by
  rw [vector_y]
  exact (pair_aux (cubic i) (relation i)).2

private theorem deriv_ext {D₁ D₂ : Derivation Base (Patch i) Ω[Patch i⁄Base]}
    (hx : D₁ (x i) = D₂ (x i)) (hy : D₁ (y i) = D₂ (y i)) : D₁ = D₂ := by
  have h : D₁.compAlgebraMap (MvPolynomial (Fin 3) Base) =
      D₂.compAlgebraMap (MvPolynomial (Fin 3) Base) := by
    refine MvPolynomial.derivation_ext fun j => ?_
    change D₁ (coord i j) = D₂ (coord i j)
    rcases indices i j with rfl | rfl | rfl
    · rw [coord_self, Derivation.map_one_eq_zero, Derivation.map_one_eq_zero]
    · exact hx
    · exact hy
  apply Derivation.ext
  intro z
  obtain ⟨F, rfl⟩ := patchMap_surjective family.polynomial i z
  exact Derivation.congr_fun h F

/-- Every relative differential is a multiple of the form, with its
coefficient read off by the tangent derivation and division by a unit. -/
theorem vector_smul_form (z : Ω[Patch i⁄Base]) :
    (vector i).liftKaehlerDifferential z • form i = coeff (Patch i) i • z := by
  have h : (LinearMap.toSpanSingleton (Patch i) _ (form i)).comp
      (vector i).liftKaehlerDifferential =
      coeff (Patch i) i • LinearMap.id (R := Patch i) (M := Ω[Patch i⁄Base]) := by
    apply Derivation.liftKaehlerDifferential_unique
    apply deriv_ext i
    · change (vector i).liftKaehlerDifferential (dx i) • form i = _
      rw [dx, Derivation.liftKaehlerDifferential_comp_D]
      exact pair_x i
    · change (vector i).liftKaehlerDifferential (dy i) • form i = _
      rw [dy, Derivation.liftKaehlerDifferential_comp_D]
      exact pair_y i
  exact DFunLike.congr_fun h z

end UniformSkoda.Examples.Cubic.Presentation

namespace UniformSkoda.Examples.Cubic

open Presentation

/-- The relative Kähler differential module is free of rank one on
the entire affine patch. The equivalence is evaluation at the explicit
tangent vector, which pairs with the displayed form to a unit. -/
def differentialEquiv (i : Fin 3) : Ω[Patch i⁄Base] ≃ₗ[Patch i] Patch i := by
  refine LinearEquiv.ofBijective (vector i).liftKaehlerDifferential ⟨?_, ?_⟩
  · intro u v he
    apply (isUnit_coeff (Patch i) i).smul_left_cancel.mp
    rw [← vector_smul_form, ← vector_smul_form, he]
  · intro r
    obtain ⟨a, ha⟩ := (isUnit_coeff (Patch i) i).exists_right_inv
    refine ⟨(r * a) • form i, ?_⟩
    rw [map_smul, vector_form, smul_eq_mul, mul_assoc, mul_comm a, ha, mul_one]

/-- The dimension calculation holds at every prime, including those
which are not closed points. -/
theorem rank_prime (i : Fin 3) (q : PrimeSpectrum (Patch i)) :
    Module.rankAtStalk Ω[Patch i⁄Base] q = 1 := by
  have : Nontrivial (Patch i) := (Ideal.Quotient.mk q.asIdeal).domain_nontrivial
  rw [Module.rankAtStalk_eq_of_equiv (differentialEquiv i), Module.rankAtStalk_self]
  rfl

/-- Relative dimension of the punctured cubic at every complex point. -/
theorem rank (i : Fin 3) (q : ComplexPoint (Patch i)) :
    Module.rankAtStalk Ω[Patch i⁄Base] q.prime = 1 :=
  rank_prime i q.prime

end UniformSkoda.Examples.Cubic
