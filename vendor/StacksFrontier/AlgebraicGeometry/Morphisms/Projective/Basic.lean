-- Adapted to Lean and Mathlib 4.37.1 for Yang Li, Theorem 1.3.
-- Keep the definitions and constructors, omitting separatedness and the doubled-origin example.
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Restrict
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.SymAlgebraQcohPieces.Basic

/-!
# Projective morphisms defined by finite-type projective bundles

The projective bundle is the glued relative Proj of the symmetric algebra.
The homogeneous pieces are quasi-coherent by the affine section calculation.
-/

@[expose] public section

open CategoryTheory
open Stacks.SymGraded

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- **Stacks Project, Tag 01W8, first condition.** A morphism `f : X ⟶ S` is *projective* if
`X` is isomorphic, as a scheme over `S`, to a closed subscheme of the projective bundle
`𝐏(ℰ) = Proj_S(Sym(ℰ))` of some quasi-coherent `𝒪_S`-module `ℰ` of finite type — equivalently,
if there is a closed immersion `i : X ⟶ 𝐏(ℰ)` with `i` followed by the projection equal to
`f`. -/
@[stacks 01W8 "projective", ega "II 5.5.2"]
def IsProjective (f : X ⟶ S) : Prop :=
  ∃ (E : S.Modules) (_ : E.IsQuasicoherent) (_ : E.IsFiniteType)
      (hqc : IsQuasicoherentPieces E) (i : X ⟶ (schemeProjectiveBundle E hqc).scheme),
    IsClosedImmersion i ∧ i ≫ (schemeProjectiveBundle E hqc).toBase = f

/-- A closed immersion into the projective bundle of a quasi-coherent module of finite type,
over the base, exhibits its target's projection as a projective morphism. This is the way to
produce a `AlgebraicGeometry.IsProjective`: the quasi-coherence of the homogeneous pieces of
`Sym(ℰ)` is supplied here, from `Stacks.SymGraded.isQuasicoherentPieces_of_isQuasicoherent`, so
no consumer has to name it. -/
theorem isProjective_of_isClosedImmersion (E : S.Modules) [E.IsQuasicoherent] [E.IsFiniteType]
    (i : X ⟶ (schemeProjectiveBundle E (isQuasicoherentPieces_of_isQuasicoherent E)).scheme)
    [IsClosedImmersion i] {f : X ⟶ S}
    (hf : i ≫ (schemeProjectiveBundle E
      (isQuasicoherentPieces_of_isQuasicoherent E)).toBase = f) :
    IsProjective f :=
  ⟨E, ‹E.IsQuasicoherent›, ‹E.IsFiniteType›, isQuasicoherentPieces_of_isQuasicoherent E, i,
    ‹IsClosedImmersion i›, hf⟩

/-- **The projection of a projective bundle is projective.** The identity of `𝐏(ℰ)` is a closed
immersion over the base, so the condition of Tag 01W8 is satisfiable. -/
theorem isProjective_schemeProjectiveBundleToBase (E : S.Modules) [E.IsQuasicoherent]
    [E.IsFiniteType] :
    IsProjective (schemeProjectiveBundle E (isQuasicoherentPieces_of_isQuasicoherent E)).toBase :=
  isProjective_of_isClosedImmersion E (𝟙 _) (Category.id_comp _)

/-- **Stacks Project, Tag 01W8, third condition.** A morphism `f : X ⟶ S` is *locally
projective* if the base is covered by opens over each of which the restriction of `f` is
projective. -/
@[stacks 01W8 "locally projective"]
def IsLocallyProjective (f : X ⟶ S) : Prop :=
  ∃ (ι : Type u) (U : ι → S.Opens), (⨆ i, U i) = ⊤ ∧ ∀ i, IsProjective (f ∣_ U i)

end AlgebraicGeometry

end
