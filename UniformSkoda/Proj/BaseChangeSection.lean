module

public import UniformSkoda.Proj.BaseChange

/-!
# Pulling back sections under projective base change

A normalized polynomial on the original projective space pulls back
to the normalized polynomial with changed coefficients. This version
of the coordinate identity takes place on the structure sheaf.
-/

public section
noncomputable section

open MvPolynomial AlgebraicGeometry CategoryTheory

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {R T : Type u} [CommRing R] [CommRing T] (a : R →+* T) {d : ℕ}

private theorem changeBase_awayToSection_aux (i : Fin d) {Y : MvPolynomial (Fin d) T}
    (h : changeGraded a d (X i) = Y)
    (hle : Proj.basicOpen (grading T d) Y ≤ changeBase a d ⁻¹ᵁ standard R i) :
    Proj.awayToSection (grading R d) (X i) ≫
      (changeBase a d).appLE (standard R i) (Proj.basicOpen (grading T d) Y) hle =
    CommRingCat.ofHom (changeAway a i Y h) ≫ Proj.awayToSection (grading T d) Y := by
  subst Y
  exact Proj.awayToSection_comp_appLE (changeGraded a d) _ (mem_one R i)

/-- The standard section-ring identification commutes with pullback. -/
@[reassoc] theorem changeBase_awayToSection (i : Fin d) :
    Proj.awayToSection (grading R d) (X i) ≫
      (changeBase a d).appLE (standard R i) (standard T i) (changeBase_preimage_standard a i).ge =
    CommRingCat.ofHom (changeAffine a i) ≫ Proj.awayToSection (grading T d) (X i) :=
  changeBase_awayToSection_aux a i (changeGraded_X a i) _

/-- Pullback on a standard open replaces the coefficients and preserves
all normalized homogeneous coordinates. -/
theorem changeBase_sectionMap (i : Fin d) (P : MvPolynomial (Fin d) R) :
    ((changeBase a d).appLE (standard R i) (standard T i)
      (changeBase_preimage_standard a i).ge).hom (sectionMap R i P) =
    sectionMap T i (MvPolynomial.map a P) := by
  have he := ConcreteCategory.congr_hom (changeBase_awayToSection a i) (normalize R i P)
  change _ = (Proj.awayToSection (grading T d) (X i)).hom
    (changeAffine a i (normalize R i P)) at he
  rw [changeAffine_normalize] at he
  exact he

end UniformSkoda.ProjectiveScheme
