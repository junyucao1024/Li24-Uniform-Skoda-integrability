-- Adapted to Lean and Mathlib 4.37.1 for Yang Li, Theorem 1.3.
-- Omit composition, the Segre embedding and other unused base change results.
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Limits.ProjectiveSpace

/-!
# Projective morphisms over a scheme

The closed immersion definition and the proof of properness are excerpted from
AxiomMath/Stacks, StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- **Stacks Project, Tag 01W8 (H-projective).** A morphism `f : X ⟶ S` is H-projective if
for some `n` there is a closed immersion `X ⟶ ℙⁿ_S` over `S`. -/
@[stacks 01W8 "H-projective"]
def IsProjectiveMorphism (f : X ⟶ S) : Prop :=
  ∃ n : ℕ, ∃ i : X ⟶ projectiveSpaceOver n S,
    IsClosedImmersion i ∧ i ≫ (projectiveSpaceOver n S ↘ S) = f

/-- A morphism of schemes is locally H-projective if its base change to every member of some
open cover of the base is H-projective. This is the hypothesis of Lemma 01WC with clause (1)
of Definition 01W8 replaced by clause (2); see the implementation notes. -/
def IsLocallyProjectiveMorphism (f : X ⟶ S) : Prop :=
  ∃ 𝒰 : S.OpenCover.{u}, ∀ i : 𝒰.I₀, IsProjectiveMorphism (pullback.snd f (𝒰.f i))

/-- Projective space is proper over its base. This is
`AlgebraicGeometry.ProjectiveSpace.instIsProperOver` transported to the tag-01NF spelling of
projective space, which is the same scheme. -/
theorem isProper_projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) :
    IsProper (projectiveSpaceOver n S ↘ S) :=
  ProjectiveSpace.instIsProperOver n S

/-- **An H-projective morphism is proper.** A closed immersion is finite, hence proper, and
projective space is proper over its base. -/
theorem isProper_of_isProjectiveMorphism (f : X ⟶ S) (hf : IsProjectiveMorphism f) :
    IsProper f := by
  obtain ⟨n, i, hi, rfl⟩ := hf
  have := hi
  have := isProper_projectiveSpaceOver n S
  infer_instance

/-- **A locally H-projective morphism is proper.** Properness is Zariski-local at the target,
so this reduces to `AlgebraicGeometry.isProper_of_isProjectiveMorphism` on each member of the
cover.

Lemma 01WC is stated for *locally projective* morphisms, i.e. for clause (3) of Definition
01W8, which Lemma 01WB identifies with the hypothesis here; that form of the lemma is
`AlgebraicGeometry.isProper_of_isLocallyProjective` of
`StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective`, which is downstream of
this file because Lemma 01WB is. -/
theorem isProper_of_isLocallyProjectiveMorphism (f : X ⟶ S)
    (hf : IsLocallyProjectiveMorphism f) : IsProper f := by
  obtain ⟨𝒰, h⟩ := hf
  exact IsZariskiLocalAtTarget.of_openCover (P := @IsProper) 𝒰 fun i =>
    isProper_of_isProjectiveMorphism _ (h i)

end AlgebraicGeometry

end
