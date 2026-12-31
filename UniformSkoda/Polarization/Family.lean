module

public import UniformSkoda.Punctured.Graph
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Geometric hypotheses for the polarization construction

Li §1. Properness gives separatedness over the punctured base. Since
the base is open in an affine scheme the total space is separated.
Smoothness of the original curve supplies the remaining finite type
condition for the complex scalar maps.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory UniformSkoda.Reduction

namespace UniformSkoda.Punctured

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} (π : Z ⟶ (curve p).toScheme) [IsProper π]

/-- The complex structure map of a proper family over a smooth punctured
affine curve is locally of finite type. -/
theorem locallyOfFiniteType_complexBase
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))] :
    LocallyOfFiniteType (complexBase π) := by
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) :=
    SmoothOfRelativeDimension.smooth (n := 1) (f := _)
  unfold complexBase affineBase
  infer_instance

include π in
/-- Separation needs no smoothness assumption on the affine base. -/
theorem separated_of_proper : Z.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from (affineBase π)]
  unfold affineBase
  infer_instance

include π in
theorem quasiSeparated_of_proper : QuasiSeparatedSpace Z := by
  let := separated_of_proper π
  infer_instance

end UniformSkoda.Punctured
