module

public import StacksFrontier.AlgebraicGeometry.RelativeProj.Assembled
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Properness on the affine charts of a relative Proj

For Yang Li §1 we use the relative Proj assembled in AxiomMath/Stacks,
Tag 01NQ. We verify properness on the given charts by applying Mathlib's
absolute Proj theorem. The grading in degree zero only needs a surjection
from the functions on the base.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.RelativeProj Stacks.AlgebraicGeometry.RelativeProjBridge

namespace UniformSkoda.ProjectiveMorphism

universe u

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U : S.Opens)

/-- Finite generation in degree one gives a finite type section ring
over the degree-zero subring. -/
theorem finiteType_sectionRing
    (hgen : Algebra.adjoin (A.grading U 0) (A.grading U 1 : Set (A.sectionRing U)) = ⊤)
    {n : ℕ} (y : Fin n → A.sectionRing U)
    (hspan : ∀ z ∈ A.grading U 1,
      ∃ c : Fin n → Γ(S, U), z = ∑ j, A.strHom U (c j) * y j) :
    Algebra.FiniteType (A.grading U 0) (A.sectionRing U) := by
  classical
  refine ⟨⟨Finset.univ.image y, ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply top_unique
  rw [← hgen]
  apply Algebra.adjoin_le
  intro z hz
  obtain ⟨c, rfl⟩ := hspan z hz
  refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ ?_
  · exact Subalgebra.algebraMap_mem _ (⟨_, A.strHom_mem U (c j)⟩ : A.grading U 0)
  · exact Algebra.subset_adjoin ⟨j, rfl⟩

/-- The projection of an affine chart factors through the spectrum of
its degree-zero subring, a closed subscheme of the chosen affine open. -/
theorem isProper_chart (hU : IsAffineOpen U)
    (hzero : ∀ z ∈ A.grading U 0, ∃ r : Γ(S, U), A.strHom U r = z)
    (hfin : Algebra.FiniteType (A.grading U 0) (A.sectionRing U)) :
    IsProper (projInclusionToOpen A U hU) := by
  let V : S.AffineZariskiSite := ⟨U, hU⟩
  have hsurj : Function.Surjective (A.toGradedAlgebra.strZero V).hom := by
    intro z
    change A.grading U 0 at z
    obtain ⟨r, hr⟩ := hzero z.val z.property
    exact ⟨r, Subtype.ext ((A.toGradedAlgebra.coe_strZero_apply V r).trans hr)⟩
  have : IsFinite (Spec.map (A.toGradedAlgebra.strZero V)) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.Finite.of_surjective _ hsurj)
  change IsProper (Proj.toSpecZero (A.grading U) ≫
    Spec.map (A.toGradedAlgebra.strZero V) ≫ hU.isoSpec.inv)
  have h₁ : IsProper (Proj.toSpecZero (A.grading U)) := inferInstance
  have h₂ : IsProper (Spec.map (A.toGradedAlgebra.strZero V)) := inferInstance
  have h₃ : IsProper hU.isoSpec.inv := inferInstance
  exact MorphismProperty.comp_mem @IsProper _ _ h₁
    (MorphismProperty.comp_mem @IsProper _ _ h₂ h₃)

/-- Properness of a relative Proj can be checked on its absolute Proj charts. -/
theorem isProper_toBase (P : RelativeProjData A)
    (h : ∀ V : S.Opens, ∀ hV : IsAffineOpen V, IsProper (projInclusionToOpen A V hV)) :
    IsProper P.toBase := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsProper) _
    (iSup_affineOpens_eq_top S) fun V => ?_
  have := h V.val V.property
  rw [← IsPullback.isoIsPullback_hom_snd _ _
    (isPullback_morphismRestrict P.toBase V.val).flip (P.chart_isPullback V.val V.property)]
  infer_instance

end UniformSkoda.ProjectiveMorphism
