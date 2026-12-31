module

public import UniformSkoda.Polarization.MorphismScalar

/-!
# Ring maps defined by projective coordinates

On each open, substitute the given ratios for the normalized
coordinates. On an intersection the ratio defining the second open
is a unit. Localization supplies a common map from the homogeneous
coordinate ring of the intersection, and the change of coordinates
identity determines its two restrictions.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Polarization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {d : ℕ}

theorem localizationElem_eq_ratio (i j : Fin d) :
    Away.isLocalizationElem (mem_one ℂ i) (mem_one ℂ j) = ratio ℂ i j := by
  unfold ratio Away.isLocalizationElem
  simp only [pow_one]

/-- Agreement of the two evaluations on coefficients and the transition
rule for ratios give a common evaluation on the intersection. -/
theorem exists_overlap_map {R : Type} [CommRing R] {i j : Fin d}
    (f : Affine ℂ i →+* R) (g : Affine ℂ j →+* R)
    (hC : ∀ z, f (normalize ℂ i (C z)) = g (normalize ℂ j (C z)))
    (hr : ∀ k, f (ratio ℂ i j) * g (ratio ℂ j k) = f (ratio ℂ i k)) :
    ∃ h : Both ℂ i j →+* R, h.comp (left ℂ i j) = f ∧ h.comp (right ℂ i j) = g := by
  have hu : IsUnit (f (ratio ℂ i j)) :=
    isUnit_iff_exists_inv.mpr ⟨g (ratio ℂ j i), by rw [hr, ratio_self, map_one]⟩
  let := (left ℂ i j).toAlgebra
  have : IsLocalization.Away (ratio ℂ i j) (Both ℂ i j) := by
    rw [← localizationElem_eq_ratio]
    exact Away.isLocalization_mul (mem_one ℂ i) (mem_one ℂ j) rfl one_ne_zero
  let h := IsLocalization.Away.lift (S := Both ℂ i j) _ hu
  have he (x) : h (left ℂ i j x) = f x := IsLocalization.Away.lift_eq _ hu x
  refine ⟨h, RingHom.ext he, affine_hom_ext j ?_ ?_⟩
  · intro z
    rw [RingHom.comp_apply, change_constants, he, hC]
  · intro k
    apply hu.mul_left_cancel
    rw [hr, ← he, RingHom.comp_apply, ← he, ← map_mul, change_coordinates]

namespace Coordinates

variable {X : Scheme.{0}} (A : Coordinates X d) (σ : X ⟶ ground)

/-- Substitute the ratios of the `i`th open into a polynomial. -/
@[expose] def polynomial (i : Fin d) : MvPolynomial (Fin d) ℂ →+* Γ(X, A.U i) :=
  eval₂Hom (scalar σ (A.U i)) (A.r i)

theorem polynomial_X (i j : Fin d) : A.polynomial σ i (MvPolynomial.X j) = A.r i j :=
  eval₂Hom_X' _ _ _

theorem polynomial_self (i : Fin d) : A.polynomial σ i (MvPolynomial.X i) = 1 :=
  (A.polynomial_X σ i i).trans (A.self i)

/-- Evaluation on the coordinate ring of the standard affine chart. -/
@[expose] def affineMap (i : Fin d) : Affine ℂ i →+* Γ(X, A.U i) :=
  affineEval i (A.polynomial σ i) (A.polynomial_self σ i)

theorem affineMap_normalize (i : Fin d) :
    (A.affineMap σ i).comp (normalize ℂ i) = A.polynomial σ i :=
  affineEval_normalize i _ _

theorem affineMap_ratio (i j : Fin d) : A.affineMap σ i (ratio ℂ i j) = A.r i j :=
  (affineEval_ratio i _ _ j).trans (A.polynomial_X σ i j)

theorem affineMap_C (i : Fin d) (z : ℂ) :
    A.affineMap σ i (normalize ℂ i (C z)) = scalar σ (A.U i) z :=
  (affineEval_C i _ _ z).trans (eval₂Hom_C _ _ _)

/-- On the actual intersection of the two coordinate opens, both ring
maps are induced by a single map out of the homogeneous localization. -/
theorem exists_overlap (i j : Fin d) :
    ∃ h : Both ℂ i j →+* Γ(X, A.U i ⊓ A.U j),
      h.comp (left ℂ i j) = (res inf_le_left).comp (A.affineMap σ i) ∧
      h.comp (right ℂ i j) = (res inf_le_right).comp (A.affineMap σ j) := by
  refine exists_overlap_map _ _ ?_ ?_
  · intro z
    rw [RingHom.comp_apply, RingHom.comp_apply, affineMap_C, affineMap_C,
      res_scalar, res_scalar]
  · intro k
    simp only [RingHom.comp_apply, affineMap_ratio]
    exact A.change i j k

end Coordinates
end UniformSkoda.Polarization
