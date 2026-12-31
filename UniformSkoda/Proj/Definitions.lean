module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import UniformSkoda.Reduction.Projective
public import UniformSkoda.Reduction.Polynomial

/-!
# Relative projective space, coordinates and evaluation

Common definitions for the affine charts on `Proj` and their complex
points. A chart is described by its degree-zero fractions. A section
given by normalized coordinates can also be evaluated on any nonzero
representative with the indicated coordinate nonvanishing.
-/

public section
noncomputable section

open MvPolynomial HomogeneousLocalization AlgebraicGeometry CategoryTheory
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable (T : Type*) [CommRing T] {d : ℕ}

/-- The standard grading of the polynomial algebra in `d` variables. -/
abbrev grading (d : ℕ) := homogeneousSubmodule (Fin d) T

/-- The affine ring of the standard open where `X i` is invertible. -/
abbrev Affine (i : Fin d) := HomogeneousLocalization.Away (grading T d) (X i)

/-- The constants in the zeroth graded piece. -/
@[expose] def constants (d : ℕ) : T →+* grading T d 0 where
  toFun t := ⟨C t, isHomogeneous_C _ _⟩
  map_one' := Subtype.ext (map_one C)
  map_mul' x y := Subtype.ext (map_mul C x y)
  map_zero' := Subtype.ext (map_zero C)
  map_add' x y := Subtype.ext (map_add C x y)

theorem mem_one (i : Fin d) : X i ∈ grading T d 1 := isHomogeneous_X T i

/-- The section `X l / X i`. -/
@[expose] def ratio (i l : Fin d) : Affine T i :=
  Away.mk (grading T d) (mem_one T i) 1 (X l) (by simpa using mem_one T l)

/-- Substitute normalized coordinates into any polynomial. -/
@[expose] def normalize (i : Fin d) : MvPolynomial (Fin d) T →+* Affine T i :=
  eval₂Hom ((algebraMap (grading T d 0) (Affine T i)).comp (constants T d)) (ratio T i)

/-- Projective space of lines on `d` homogeneous coordinates over `T`. -/
abbrev Space (d : ℕ) := Proj (grading T d)

/-- The standard affine open `D₊(X i)` in projective space. -/
abbrev standard (i : Fin d) : (Space T d).Opens := Proj.basicOpen (grading T d) (X i)

/-- Normalized polynomials as sections of the actual structure sheaf. -/
@[expose] def sectionMap (i : Fin d) :
    MvPolynomial (Fin d) T →+* Γ(Space T d, standard T i) :=
  (Proj.awayToSection (grading T d) (X i)).hom.comp (normalize T i)

end

section
universe u
variable (T : Type u) [CommRing T]

/-- The structural projection of projective space. -/
@[expose] def projection (d : ℕ) : Space T d ⟶ Spec (.of T) :=
  Proj.toSpecZero (grading T d) ≫ Spec.map (CommRingCat.ofHom (constants T d))

end

variable {T : Type*} [CommRing T] [Algebra ℂ T] {d : ℕ}
  (q : ComplexPoint T) (P : Point d)

/-- Evaluation of a degree-zero fraction when its denominator is nonvanishing. -/
@[expose] def atAway {g : MvPolynomial (Fin d) T}
    (hg : q.polynomialPoint P.rep g ≠ 0) : Away (grading T d) g →+* ℂ :=
  (Localization.awayLift (q.polynomialPoint P.rep).toRingHom g (isUnit_iff_ne_zero.mpr hg)).comp
    (algebraMap _ (Localization.Away g))

end UniformSkoda.ProjectiveScheme
