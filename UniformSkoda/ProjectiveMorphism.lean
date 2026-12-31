module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Basic
public import UniformSkoda.ProjectiveMorphismCharts
import StacksFrontier.AlgebraicGeometry.LocallyProjectiveHProjective.Sym

/-!
# Projective morphisms are proper

Li §1 uses projectivity of a family over the punctured base curve. We
use condition (1) of Stacks Tag 01W8 from AxiomMath/Stacks, hence allow
the projective bundle of any finite-type quasi-coherent module. We apply
the affine chart argument directly to the symmetric algebra of that
module. This also proves the locally projective case of Tag 01WC.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.SymGraded Stacks.LocallyProjectiveHProjective

namespace UniformSkoda

universe u

variable {X S : Scheme.{u}}

/-- The relative Proj of the symmetric algebra of a finite-type
quasi-coherent module is proper over the base. -/
theorem isProper_projectiveBundle (E : S.Modules) [E.IsQuasicoherent] [E.IsFiniteType]
    (hqc : IsQuasicoherentPieces E) :
    IsProper (schemeProjectiveBundle E hqc).toBase := by
  apply ProjectiveMorphism.isProper_toBase
  intro V hV
  apply ProjectiveMorphism.isProper_chart _ _ hV
  · exact exists_strHom_eq E hqc hV
  · obtain ⟨n, y, _, hspan⟩ := exists_fin_span_grading_one E hqc hV
    exact ProjectiveMorphism.finiteType_sectionRing _ _
      ((schemeSheafGradedAlgebra E hqc).adjoin_grading_one_eq_top V
        (isGeneratedInDegreeOneAt_schemeSheafGradedAlgebra E hqc hV)) y hspan

/-- Properness for projective morphisms in the sense of Tag 01W8 (1). -/
theorem isProper_of_isProjective {f : X ⟶ S} (hf : AlgebraicGeometry.IsProjective f) :
    IsProper f := by
  obtain ⟨E, hq, hft, hqc, i, hi, rfl⟩ := hf
  have := isProper_projectiveBundle E hqc
  infer_instance

/-- Properness for the open-cover formulation of projectivity, Tag 01WC. -/
theorem isProper_of_isLocallyProjective {f : X ⟶ S} (hf : AlgebraicGeometry.IsLocallyProjective f) :
    IsProper f := by
  obtain ⟨ι, U, hU, h⟩ := hf
  exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsProper) U hU
    fun i => isProper_of_isProjective (h i)

end UniformSkoda
