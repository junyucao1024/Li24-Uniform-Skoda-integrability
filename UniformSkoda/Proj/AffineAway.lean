module

public import UniformSkoda.Proj.BaseChange
public import UniformSkoda.Proj.AffineAwayGeneral

/-!
# Standard affine opens over the punctured base

Restricting the projective space to the principal open of the base
defined by a parameter localizes each standard affine ring at the
normalized constant section of that parameter.
-/

public section
noncomputable section

open MvPolynomial

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type*} [CommRing R] {d : ℕ}

/-- The map on the standard chart induced by inverting a parameter on
the base is localization at the pullback of that parameter. -/
theorem changeAffine_isLocalization (s : R) (i : Fin d) :
    letI := (changeAffine (algebraMap R (Localization.Away s)) i).toAlgebra
    IsLocalization.Away (normalize R i (C s)) (Affine (Localization.Away s) i) :=
  affine_isLocalization_of_normalize s i _ (changeAffine_normalize _ i)

end UniformSkoda.ProjectiveScheme
