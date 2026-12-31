module

public import UniformSkoda.Proj.BaseChangeProjection
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Cartesian squares on standard projective charts

A standard open of projective space pulls back to the corresponding
standard open after changing the coefficient ring. Consequently a square
with this change of base as its top edge can be tested on the spectra
of the normalized affine rings.
-/

public section
noncomputable section

open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {R T : Type u} [CommRing R] [CommRing T] (a : R →+* T) {d : ℕ}

/-- The preimage of the `i`th affine chart is given by coefficient
substitution on the normalized ring. -/
theorem isPullback_awayι_changeBase (i : Fin d) :
    IsPullback (Proj.awayι (grading T d) (X i) (mem_one T i) one_pos)
      (Spec.map (CommRingCat.ofHom (changeAffine a i))) (changeBase a d)
      (Proj.awayι (grading R d) (X i) (mem_one R i) one_pos) := by
  refine (IsOpenImmersion.isPullback _ _ _ _ (awayι_changeBase a i) ?_).flip
  rw [Proj.opensRange_awayι, Proj.opensRange_awayι]
  exact changeBase_preimage_standard a i

/-- Test a square along a change of coefficient ring on the explicit
standard affine charts. The comparison to the abstract pulled-back
cover uses the preceding cartesian square of open immersions. -/
theorem isPullback_of_awayι_changeBase {Y Z : Scheme.{u}}
    (f : Space T d ⟶ Y) (g : Space R d ⟶ Z) (h : Y ⟶ Z)
    (H : ∀ i : Fin d, IsPullback (Spec.map (CommRingCat.ofHom (changeAffine a i)))
      (Proj.awayι (grading T d) (X i) (mem_one T i) one_pos ≫ f)
      (Proj.awayι (grading R d) (X i) (mem_one R i) one_pos ≫ g) h) :
    IsPullback (changeBase a d) f g h := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (standardAffineCover R d).openCover
    fun (i : Fin d) => ?_
  have hi := isPullback_awayι_changeBase a i
  refine (H i).of_iso hi.isoPullback (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans hi.isoPullback_hom_snd.symm
  · exact (Category.comp_id _).trans (hi.isoPullback_hom_fst_assoc f).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end UniformSkoda.ProjectiveScheme
