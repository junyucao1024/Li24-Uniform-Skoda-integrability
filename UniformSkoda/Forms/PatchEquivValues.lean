module

public import UniformSkoda.Forms.PatchEquiv
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.Tactic

/-!
# Fractions and complex points of the punctured patch

Li, (1)–(2), §3.1. Identify regular functions with fractions in the
cleared model under the patch equivalence. For a complex point over the
punctured base, evaluation on the cleared polynomials determines the
values of all regular functions with localized coefficients.
-/

public section

noncomputable section

open MvPolynomial

namespace UniformSkoda.Reduction.Projective.AlgebraicFamily

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k : ℕ}
    (F : AlgebraicFamily s d k) (i : Fin d)

/-- The inverse image of a polynomial over the punctured base,
written with any common power of the parameter as denominator. -/
theorem patchEquiv_symm_fraction (P : MvPolynomial (Fin d) (Localization.Away s))
    (Q : MvPolynomial (Fin d) R) (n : ℕ)
    (hQ : MvPolynomial.map (algebraMap R (Localization.Away s)) Q =
      P * C (algebraMap R (Localization.Away s) s ^ n)) :
    (F.patchEquiv i).symm (patchMap F.polynomial i P) =
      algebraMap _ _ (patchMap F.numerator i Q) *
        IsLocalization.Away.invSelf (patchParameter F.numerator i s) ^ n := by
  have he := F.patchEquiv_symm_map i Q
  rw [hQ, map_mul, map_mul, map_pow, map_pow, map_pow, F.patchEquiv_symm_C] at he
  rw [← he, mul_assoc, ← mul_pow, ← patchParameter, IsLocalization.Away.mul_invSelf,
    one_pow, mul_one]

/-- Any scalar on the punctured curve has the same fraction expression
in the localized affine coordinate ring. -/
theorem patchEquiv_symm_C_fraction (a : Localization.Away s) (r : R) (n : ℕ)
    (ha : a * algebraMap R (Localization.Away s) s ^ n =
      algebraMap R (Localization.Away s) r) :
    (F.patchEquiv i).symm (patchMap F.polynomial i (C a)) =
      algebraMap _ _ (patchMap F.numerator i (C r)) *
        IsLocalization.Away.invSelf (patchParameter F.numerator i s) ^ n := by
  apply F.patchEquiv_symm_fraction
  rw [map_C, ← map_mul, ha]

/-- The distinguished inverse of the parameter becomes the image of
the inverse parameter from the original base. -/
theorem patchEquiv_invSelf :
    F.patchEquiv i (IsLocalization.Away.invSelf (patchParameter F.numerator i s)) =
      patchMap F.polynomial i (C (IsLocalization.Away.invSelf s)) := by
  symm
  apply (F.patchEquiv i).symm_apply_eq.mp
  rw [F.patchEquiv_symm_C_fraction i _ 1 1 (by
    rw [pow_one, mul_comm, IsLocalization.Away.mul_invSelf, map_one])]
  rw [map_one, map_one, map_one, one_mul, pow_one]

/-- The point of the original affine chart attached to an evaluation on
the localized ring takes each polynomial to its prescribed complex value. -/
theorem patchEquiv_symm_point
    (x : ComplexPoint (Localization.Away (patchParameter F.numerator i s)))
    (b : ComplexPoint (Localization.Away s)) (w : Vec d)
    (hx : ∀ Q, x (algebraMap _ _ (patchMap F.numerator i Q)) =
      ComplexPoint.polynomialPoint (ComplexPoint.restrict R b) w Q)
    (P : MvPolynomial (Fin d) (Localization.Away s)) :
    x ((F.patchEquiv i).symm (patchMap F.polynomial i P)) =
      ComplexPoint.polynomialPoint b w P := by
  let := MvPolynomial.algebraMvPolynomial (σ := Fin d) (R := R) (S := Localization.Away s)
  let y := (x.comp (F.patchEquiv i).symm.toAlgHom).comp (patchMap F.polynomial i)
  have he : y.toRingHom = (ComplexPoint.polynomialPoint b w).toRingHom := by
    apply IsLocalization.ringHom_ext ((Submonoid.powers s).map (C (σ := Fin d)))
    apply RingHom.ext
    intro Q
    change x ((F.patchEquiv i).symm (patchMap F.polynomial i
      (algebraMap (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) (Localization.Away s)) Q))) =
        ComplexPoint.polynomialPoint b w (algebraMap _ _ Q)
    rw [MvPolynomial.algebraMap_def, patchEquiv_symm_map, hx, ComplexPoint.polynomialPoint_map]
  exact DFunLike.congr_fun he P

end UniformSkoda.Reduction.Projective.AlgebraicFamily
