module

public import UniformSkoda.Polarization.MorphismScalar
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Generators on an affine nonvanishing locus

On an affine open of a scheme locally of finite type over the complex
numbers the structure map gives a finitely generated complex algebra.
The generators are expressed as regular functions and evaluation uses
the same scalar map as the ratios of the projective coordinates.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Polarization

variable {X : Scheme.{0}} (σ : X ⟶ ground) [LocallyOfFiniteType σ]

/-- Finite type for the actual complex scalar map on an affine open. -/
theorem finiteType_scalar (U : X.Opens) (hU : IsAffineOpen U) :
    (scalar σ U).FiniteType := by
  rw [show scalar σ U = (affineScalars σ ⟨U, hU⟩).hom from scalar_of_affine σ ⟨U, hU⟩]
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
  rw [spec_affineScalars]
  exact locallyOfFiniteType_comp hU.fromSpec σ

/-- Choose finitely many functions generating the affine coordinate
ring over the complex numbers. -/
theorem exists_affine_generators (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ (d : ℕ) (g : Fin d → Γ(X, U)),
      Function.Surjective (MvPolynomial.eval₂Hom (scalar σ U) g) := by
  let := (scalar σ U).toAlgebra
  have h : Algebra.FiniteType ℂ Γ(X, U) := finiteType_scalar σ U hU
  obtain ⟨d, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  refine ⟨d, φ ∘ MvPolynomial.X, ?_⟩
  rw [MvPolynomial.aeval_unique φ] at hφ
  exact hφ

end UniformSkoda.Polarization
