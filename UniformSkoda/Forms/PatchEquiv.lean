module

public import UniformSkoda.Reduction.AlgebraicFamily
public import UniformSkoda.Reduction.AffinePatch
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.Tactic

/-!
# The affine patch before and after clearing denominators

Li, (1)–(2), §3.1. Restricting the affine patch of the cleared equations
to the principal open set of the parameter recovers the affine patch of
the original punctured family. We construct the two algebra maps and
prove that they are inverse on the coordinate rings. Each equation
can have its own denominator. No cancellation is made before localization.
-/

public section

noncomputable section

open MvPolynomial

namespace UniformSkoda.Reduction.Projective.AlgebraicFamily

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k : ℕ}
    (F : AlgebraicFamily s d k) (i : Fin d)

attribute [local instance] MvPolynomial.algebraMvPolynomial

private local instance polynomial_tower : IsScalarTower ℂ (MvPolynomial (Fin d) R)
    (MvPolynomial (Fin d) (Localization.Away s)) :=
  IsScalarTower.of_algebraMap_eq fun z => by
    rw [MvPolynomial.algebraMap_def]
    change C (algebraMap ℂ (Localization.Away s) z) =
      MvPolynomial.map (algebraMap R (Localization.Away s)) (C (algebraMap ℂ R z))
    rw [map_C, IsScalarTower.algebraMap_apply ℂ R (Localization.Away s)]

private local instance polynomial_localization :
    IsLocalization.Away (C (σ := Fin d) s)
      (MvPolynomial (Fin d) (Localization.Away s)) := by
  unfold IsLocalization.Away
  rw [← Submonoid.map_powers]
  infer_instance

private def toOriginalPoly :
    MvPolynomial (Fin d) R →ₐ[ℂ] patchRing F.polynomial i :=
  (patchMap F.polynomial i).comp (mapAlgHom (IsScalarTower.toAlgHom ℂ R (Localization.Away s)))

private theorem toOriginalPoly_apply (P : MvPolynomial (Fin d) R) :
    F.toOriginalPoly i P =
      patchMap F.polynomial i (MvPolynomial.map (algebraMap R (Localization.Away s)) P) := rfl

private theorem numerator_le_ker :
    patchIdeal F.numerator i ≤ RingHom.ker (F.toOriginalPoly i).toRingHom := by
  apply Ideal.span_le.mpr
  intro P hP
  change F.toOriginalPoly i P = 0
  rw [toOriginalPoly_apply]
  rcases hP with ⟨j, rfl⟩ | rfl
  · rw [F.map_numerator j, map_mul, patchMap_eq_zero, zero_mul]
  · rw [map_sub, map_X, map_one, map_sub, patchMap_X, map_one, sub_self]

private def toOriginal :
    patchRing F.numerator i →ₐ[ℂ] patchRing F.polynomial i :=
  Ideal.Quotient.liftₐ _ (F.toOriginalPoly i) fun _ h => F.numerator_le_ker i h

private theorem toOriginal_apply (P : MvPolynomial (Fin d) R) :
    F.toOriginal i (patchMap F.numerator i P) =
      patchMap F.polynomial i (MvPolynomial.map (algebraMap R (Localization.Away s)) P) :=
  F.toOriginalPoly_apply i P

private theorem unit_parameter :
    IsUnit (F.toOriginal i (patchParameter F.numerator i s)) := by
  rw [patchParameter, toOriginal_apply, map_C]
  exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).map
    (C (σ := Fin d))).map (patchMap F.polynomial i)

private def forward :
    Localization.Away (patchParameter F.numerator i s) →ₐ[ℂ] patchRing F.polynomial i :=
  IsLocalization.Away.liftAlgHom _ (F.unit_parameter i)

private theorem forward_apply (P : MvPolynomial (Fin d) R) :
    F.forward i (algebraMap _ _ (patchMap F.numerator i P)) =
      patchMap F.polynomial i (MvPolynomial.map (algebraMap R (Localization.Away s)) P) := by
  rw [forward, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  exact F.toOriginal_apply i P

private def toLocalized :
    MvPolynomial (Fin d) R →ₐ[ℂ] Localization.Away (patchParameter F.numerator i s) :=
  (IsScalarTower.toAlgHom ℂ (patchRing F.numerator i)
    (Localization.Away (patchParameter F.numerator i s))).comp (patchMap F.numerator i)

private theorem unit_localized : IsUnit (F.toLocalized i (C s)) :=
  IsLocalization.Away.algebraMap_isUnit (patchParameter F.numerator i s)

private def fromOriginalPoly :
    MvPolynomial (Fin d) (Localization.Away s) →ₐ[ℂ]
      Localization.Away (patchParameter F.numerator i s) :=
  IsLocalization.Away.liftAlgHom (C (σ := Fin d) s) (F.unit_localized i)

private theorem fromOriginalPoly_map (P : MvPolynomial (Fin d) R) :
    F.fromOriginalPoly i (MvPolynomial.map (algebraMap R (Localization.Away s)) P) =
      algebraMap _ _ (patchMap F.numerator i P) := by
  rw [← MvPolynomial.algebraMap_def, fromOriginalPoly, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  rfl

private theorem original_le_ker :
    patchIdeal F.polynomial i ≤ RingHom.ker (F.fromOriginalPoly i).toRingHom := by
  apply Ideal.span_le.mpr
  intro P hP
  change F.fromOriginalPoly i P = 0
  rcases hP with ⟨j, rfl⟩ | rfl
  · have hunit := (((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).pow
      (F.power j)).map (C (σ := Fin d))).map (F.fromOriginalPoly i)
    rw [← hunit.mul_left_eq_zero, ← map_mul, ← F.map_numerator j, fromOriginalPoly_map,
      patchMap_eq_zero, map_zero]
  · rw [map_sub, map_one, ← MvPolynomial.map_X (algebraMap R (Localization.Away s)),
      fromOriginalPoly_map, patchMap_X, map_one, sub_self]

private def backward :
    patchRing F.polynomial i →ₐ[ℂ] Localization.Away (patchParameter F.numerator i s) :=
  Ideal.Quotient.liftₐ _ (F.fromOriginalPoly i) fun _ h => F.original_le_ker i h

private theorem backward_apply (P : MvPolynomial (Fin d) (Localization.Away s)) :
    F.backward i (patchMap F.polynomial i P) = F.fromOriginalPoly i P := rfl

private theorem backward_forward :
    (F.backward i).comp (F.forward i) = AlgHom.id ℂ _ := by
  apply IsLocalization.algHom_ext (Submonoid.powers (patchParameter F.numerator i s))
  apply AlgHom.ext
  intro x
  obtain ⟨P, rfl⟩ := patchMap_surjective F.numerator i x
  change F.backward i (F.forward i (algebraMap _ _ (patchMap F.numerator i P))) =
    algebraMap _ _ (patchMap F.numerator i P)
  rw [forward_apply, backward_apply, fromOriginalPoly_map]

private theorem forward_fromOriginalPoly :
    (F.forward i).comp (F.fromOriginalPoly i) = patchMap F.polynomial i := by
  apply IsLocalization.algHom_ext (Submonoid.powers (C (σ := Fin d) s))
  apply AlgHom.ext
  intro P
  change F.forward i (F.fromOriginalPoly i (algebraMap (MvPolynomial (Fin d) R)
    (MvPolynomial (Fin d) (Localization.Away s)) P)) =
      patchMap F.polynomial i (algebraMap _ _ P)
  rw [MvPolynomial.algebraMap_def, fromOriginalPoly_map, forward_apply]

private theorem forward_backward :
    (F.forward i).comp (F.backward i) = AlgHom.id ℂ _ := by
  apply AlgHom.ext
  intro x
  obtain ⟨P, rfl⟩ := patchMap_surjective F.polynomial i x
  exact DFunLike.congr_fun (F.forward_fromOriginalPoly i) P

/-- Restricting the affine patch of the cleared equations to the
punctured base gives the original punctured affine patch. -/
def patchEquiv :
    Localization.Away (patchParameter F.numerator i s) ≃ₐ[ℂ] patchRing F.polynomial i :=
  AlgEquiv.ofAlgHom (F.forward i) (F.backward i) (F.forward_backward i) (F.backward_forward i)

/-- Compatibility with every polynomial regular before localization. -/
theorem patchEquiv_apply (P : MvPolynomial (Fin d) R) :
    F.patchEquiv i (algebraMap _ _ (patchMap F.numerator i P)) =
      patchMap F.polynomial i (MvPolynomial.map (algebraMap R (Localization.Away s)) P) :=
  F.forward_apply i P

theorem patchEquiv_C (r : R) :
    F.patchEquiv i (algebraMap _ _ (patchMap F.numerator i (C r))) =
      patchMap F.polynomial i (C (algebraMap R (Localization.Away s) r)) := by
  rw [patchEquiv_apply, map_C]

theorem patchEquiv_X (j : Fin d) :
    F.patchEquiv i (algebraMap _ _ (patchMap F.numerator i (X j))) =
      patchMap F.polynomial i (X j) := by
  rw [patchEquiv_apply, map_X]

theorem patchEquiv_parameter :
    F.patchEquiv i (algebraMap _ _ (patchParameter F.numerator i s)) =
      patchParameter F.polynomial i (algebraMap R (Localization.Away s) s) :=
  F.patchEquiv_C i s

theorem patchEquiv_symm_map (P : MvPolynomial (Fin d) R) :
    (F.patchEquiv i).symm
      (patchMap F.polynomial i (MvPolynomial.map (algebraMap R (Localization.Away s)) P)) =
    algebraMap _ _ (patchMap F.numerator i P) := by
  rw [← patchEquiv_apply, AlgEquiv.symm_apply_apply]

theorem patchEquiv_symm_C (r : R) :
    (F.patchEquiv i).symm (patchMap F.polynomial i (C (algebraMap R (Localization.Away s) r))) =
      algebraMap _ _ (patchMap F.numerator i (C r)) := by
  rw [← patchEquiv_C, AlgEquiv.symm_apply_apply]

theorem patchEquiv_symm_X (j : Fin d) :
    (F.patchEquiv i).symm (patchMap F.polynomial i (X j)) =
      algebraMap _ _ (patchMap F.numerator i (X j)) := by
  rw [← patchEquiv_X, AlgEquiv.symm_apply_apply]

end UniformSkoda.Reduction.Projective.AlgebraicFamily
