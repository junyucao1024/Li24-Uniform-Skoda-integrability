-- Adapted to Lean and Mathlib 4.37.1 for Yang Li, Theorem 1.3.
-- Keep restriction to an affine open, omitting the local freeness criterion.
module

public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentBaseChange

/-! # Restriction of sections to the spectrum of an affine open -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange
universe u

namespace Stacks.Modules

variable {X : Scheme.{u}}

/-- The image of `AlgebraicGeometry.IsAffineOpen.fromSpec` is the affine open it comes from. -/
theorem image_top_fromSpec {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U :=
  (Scheme.Hom.image_top_eq_opensRange _).trans hU.opensRange_fromSpec

/-- **The global sections of `F` restricted to `Spec Γ(X, U)` are `Γ(F, U)`**, as modules over
`Γ(X, U)`. -/
noncomputable def restrictFromSpecSectionsEquiv (F : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Γ(F.restrict hU.fromSpec, (⊤ : (Spec Γ(X, U)).Opens)) ≃ₗ[Γ(X, U)] Γ(F, U) :=
  (restrictSectionsEquiv F hU ⊤).trans
    (sectionsCongrSelf F (image_top_fromSpec hU) (fromSpec_image_le hU ⊤))

end Stacks.Modules

end
