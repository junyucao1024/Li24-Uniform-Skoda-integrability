module

public import UniformSkoda.Proj.CartesianChart
public import UniformSkoda.Proj.AffinePushout

/-!
# Projective space commutes with base change

For Li §1, this identifies relative projective space with the pullback
of the ambient projective space of a fixed embedding. The argument
works over arbitrary commutative rings and in all numbers of variables.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {R T : Type u} [CommRing R] [CommRing T]

/-- Changing the coefficient ring of projective space realizes the
scheme-theoretic pullback of its structure map, for every ring map. -/
theorem isPullback_changeBase (a : R →+* T) (d : ℕ) :
    IsPullback (changeBase a d) (projection T d) (projection R d)
      (Spec.map (CommRingCat.ofHom a)) := by
  refine isPullback_of_awayι_changeBase a _ _ _ fun i => ?_
  rw [awayι_projection, awayι_projection]
  exact (affine_isPushout a i).op.map Scheme.Spec

end UniformSkoda.ProjectiveScheme
