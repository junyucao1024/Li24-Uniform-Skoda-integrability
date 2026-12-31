module

public import UniformSkoda.Proj.BaseChange

/-!
# Change of base and the projective structure map

The morphism induced on projective space carries the spectrum of each
normalized chart to the corresponding chart by the computed ring map.
The square with the structural projection commutes, including over
coefficient rings with zero divisors.
-/

public section
noncomputable section

open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {R T : Type u} [CommRing R] [CommRing T] (a : R →+* T) {d : ℕ}

/-- The cover by the spectra of the normalized affine rings. -/
@[expose] def standardAffineCover (T : Type u) [CommRing T] (d : ℕ) :
    (Space T d).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (grading T d) X (mem_one T)
    (fun _ => one_pos) (irrelevant_variables T d).le

private theorem awayι_changeBase_aux (i : Fin d) {Y : MvPolynomial (Fin d) T}
    (h : changeGraded a d (X i) = Y) :
    Proj.awayι (grading T d) Y (h ▸ (changeGraded a d).map_mem (mem_one R i)) one_pos ≫
      changeBase a d =
    Spec.map (CommRingCat.ofHom (changeAway a i Y h)) ≫
      Proj.awayι (grading R d) (X i) (mem_one R i) one_pos := by
  subst Y
  exact Proj.awayι_comp_map (changeGraded a d) _ one_pos _ (mem_one R i)

/-- On each affine chart the base change is induced by coefficient substitution. -/
@[reassoc] theorem awayι_changeBase (i : Fin d) :
    Proj.awayι (grading T d) (X i) (mem_one T i) one_pos ≫ changeBase a d =
    Spec.map (CommRingCat.ofHom (changeAffine a i)) ≫
      Proj.awayι (grading R d) (X i) (mem_one R i) one_pos :=
  awayι_changeBase_aux a i (changeGraded_X a i)

/-- Projection to the base on the spectrum of a normalized chart. -/
@[reassoc] theorem awayι_projection (T : Type u) [CommRing T] (i : Fin d) :
    Proj.awayι (grading T d) (X i) (mem_one T i) one_pos ≫ projection T d =
      Spec.map (CommRingCat.ofHom ((normalize T i).comp C)) := by
  rw [projection, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  exact (normalize_C T i r).symm

/-- The structural projection commutes with arbitrary coefficient substitution. -/
@[reassoc] theorem changeBase_projection (d : ℕ) :
    changeBase a d ≫ projection R d = projection T d ≫ Spec.map (CommRingCat.ofHom a) := by
  refine (standardAffineCover T d).openCover.hom_ext _ _ fun (i : Fin d) => ?_
  change Proj.awayι (grading T d) (X i) (mem_one T i) one_pos ≫ _ =
    Proj.awayι (grading T d) (X i) (mem_one T i) one_pos ≫ _
  rw [awayι_changeBase_assoc, awayι_projection, awayι_projection_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  change changeAffine a i (normalize R i (C r)) = normalize T i (C (a r))
  rw [changeAffine_normalize, MvPolynomial.map_C]

end UniformSkoda.ProjectiveScheme
