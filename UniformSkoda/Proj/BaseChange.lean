module

public import UniformSkoda.Proj.Projection
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import UniformSkoda.Embedded.HomogeneousSaturation

/-!
# Projective space under a change of coefficient ring

For Li §1, the passage to the punctured affine neighbourhood of a
marked point must preserve the chosen homogeneous coordinates. Here we
construct the `Proj` map over any ring homomorphism and compute it on
each of the standard affine rings.
-/

public section
noncomputable section

open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {R T : Type u} [CommRing R] [CommRing T] (a : R →+* T) {d : ℕ}

/-- Apply the change of scalars to the coefficients of a homogeneous polynomial. -/
@[expose] def changeGraded (d : ℕ) : grading R d →+*ᵍ grading T d where
  toRingHom := MvPolynomial.map a
  map_mem {n P} hP := (show P.IsHomogeneous n from hP).map a

@[simp] theorem changeGraded_X (i : Fin d) : changeGraded a d (X i) = X i :=
  MvPolynomial.map_X _ _

theorem irrelevant_variables (T : Type u) [CommRing T] (d : ℕ) :
    (HomogeneousIdeal.irrelevant (grading T d)).toIdeal = Ideal.span (Set.range X) :=
  Embedded.Homogeneous.irrelevant_eq_idealOfVars

theorem irrelevant_le_changeGraded (d : ℕ) :
    HomogeneousIdeal.irrelevant (grading T d) ≤
      (HomogeneousIdeal.irrelevant (grading R d)).map (changeGraded a d) := by
  change (HomogeneousIdeal.irrelevant (grading T d)).toIdeal ≤
    ((HomogeneousIdeal.irrelevant (grading R d)).map (changeGraded a d)).toIdeal
  rw [HomogeneousIdeal.toIdeal_map, irrelevant_variables, irrelevant_variables, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [← changeGraded_X a i]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i))

/-- The morphism of projective spaces induced by a change of base ring. -/
@[expose] def changeBase (d : ℕ) : Space T d ⟶ Space R d :=
  Proj.map (changeGraded a d) (irrelevant_le_changeGraded a d)

@[simp] theorem changeBase_preimage_standard (i : Fin d) :
    changeBase a d ⁻¹ᵁ standard R i = standard T i := by
  rw [changeBase, standard, Proj.map_preimage_basicOpen, changeGraded_X]

/-- Map homogeneous localizations, allowing an explicit name for the
image of the element at which we localize. -/
@[expose] def changeAway (i : Fin d) (Y : MvPolynomial (Fin d) T)
    (h : changeGraded a d (X i) = Y) : Affine R i →+* Away (grading T d) Y :=
  h ▸ Away.map (changeGraded a d) (X i)

theorem changeAway_mk (i : Fin d) {Y : MvPolynomial (Fin d) T}
    (h : changeGraded a d (X i) = Y) {n : ℕ} {P : MvPolynomial (Fin d) R}
    (hp : P ∈ grading R d (n • (1 : ℕ))) :
    changeAway a i Y h (Away.mk _ (mem_one R i) n P hp) =
      Away.mk _ (h ▸ (changeGraded a d).map_mem (mem_one R i)) n
        (changeGraded a d P) ((changeGraded a d).map_mem hp) := by
  subst Y
  exact Away.map_mk (changeGraded a d) _ (mem_one R i) n P hp

/-- The induced homomorphism of standard affine rings. -/
@[expose] def changeAffine (i : Fin d) : Affine R i →+* Affine T i :=
  changeAway a i (X i) (changeGraded_X a i)

theorem changeAffine_homogeneous (i : Fin d) {P : MvPolynomial (Fin d) R} {n : ℕ}
    (hp : P ∈ grading R d (n • (1 : ℕ))) :
    changeAffine a i (normalize R i P) = normalize T i (MvPolynomial.map a P) := by
  rw [normalize_homogeneous R i hp,
    normalize_homogeneous T i (show MvPolynomial.map a P ∈ grading T d (n • (1 : ℕ))
      from (changeGraded a d).map_mem hp)]
  exact changeAway_mk a i _ hp

/-- Normalized coordinates are preserved under arbitrary base change. -/
theorem changeAffine_normalize (i : Fin d) (P : MvPolynomial (Fin d) R) :
    changeAffine a i (normalize R i P) = normalize T i (MvPolynomial.map a P) := by
  have he : (changeAffine a i).comp (normalize R i) =
      (normalize T i).comp (MvPolynomial.map a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact changeAffine_homogeneous a i (n := 0) (P := C c) (isHomogeneous_C _ c)
    · intro l
      exact changeAffine_homogeneous a i (n := 1) (P := X l) (mem_one R l)
  exact DFunLike.congr_fun he P

end UniformSkoda.ProjectiveScheme
