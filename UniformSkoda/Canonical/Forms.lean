module

public import UniformSkoda.Canonical.Differentials
public import StacksFrontier.AlgebraicGeometry.AffineExteriorPowerCompare.AffineOpenWedge
import Mathlib.Tactic

/-!
# The sections of the sheaf of algebraic differential forms

Restrict Axiom Stacks' exterior algebra of the sheaf of relative
differentials to an affine open. Combining the comparison of exterior
powers with the comparison in degree one gives the exterior powers of
the Kähler module of its ring. Naturality under shrinking the open
follows from the restriction formula on wedges of exact differentials.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AffineExteriorPower UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Canonical

attribute [local instance] affineSectionAlgebra oneQuasicoherent

variable {X : Scheme.{0}} (π : X ⟶ ground) (d : ℕ)

/-- The algebraic differential forms on the total space over `Spec ℂ`. -/
abbrev forms : X.Modules := π.relativeDifferentialForms (d : ℤ)

variable (U : X.affineOpens)

/-- A form on the coordinate ring is a section of the indicated sheaf
on the given affine open. -/
@[expose] def formsEquiv :
    (⋀[AffineSections π U]^d Ω[AffineSections π U⁄ℂ]) ≃ₗ[AffineSections π U] Γ(forms π d,U.val) :=
  (exteriorPowerCongr (oneEquiv π U) d).trans
    (affineOpenExteriorPowerΓIso π.relativeDifferentials U.property
      (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) d).symm.toLinearEquiv

set_option maxRecDepth 4096 in
/-- The image of a decomposable element under the comparison. -/
theorem formsEquiv_wedge (u : Fin d → Ω[AffineSections π U⁄ℂ]) :
    formsEquiv π d U (exteriorPower.ιMulti (AffineSections π U) d u) =
      (Scheme.Modules.exteriorAlgebra π.relativeDifferentials).toPresheafGradedAlgebra.homogeneousProd
        (op U.val) d fun i =>
          (Scheme.Modules.exteriorGenerator π.relativeDifferentials).val.app (op U.val)
            (oneEquiv π U (u i)) := by
  erw [formsEquiv, LinearEquiv.trans_apply, exteriorPowerCongr_apply, exteriorPower.map_apply_ιMulti]
  exact affineOpenExteriorPowerΓIso_inv_ιMulti π.relativeDifferentials U.property
    (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) d (fun i => oneEquiv π U (u i))

variable {U} {V : X.affineOpens}

theorem formsEquiv_res_wedge (h : V ≤ U) (u : Fin d → AffineSections π U) :
    (forms π d).presheaf.map (homOfLE (show V.val ≤ U.val from h)).op
        (formsEquiv π d U (exteriorPower.ιMulti (AffineSections π U) d
          fun i => KaehlerDifferential.D ℂ _ (u i))) =
      formsEquiv π d V (exteriorPower.ιMulti (AffineSections π V) d
        fun i => KaehlerDifferential.D ℂ _ (affineRestriction π h (u i))) := by
  rw [formsEquiv_wedge, formsEquiv_wedge]
  let E := Scheme.Modules.exteriorAlgebra π.relativeDifferentials
  let j := (homOfLE (show V.val ≤ U.val from h)).op
  refine (E.toPresheafGradedAlgebra.homogeneousProd_naturality j d _).trans ?_
  refine congrArg (E.toPresheafGradedAlgebra.homogeneousProd (op V.val) d) (funext fun i => ?_)
  rw [← oneEquiv_res_d π h]
  exact (PresheafOfModules.naturality_apply
    (Scheme.Modules.exteriorGenerator π.relativeDifferentials).val j _).symm

/-- The restriction of a section agrees with algebraic pullback of forms
along the map of rings of regular functions. -/
theorem formsEquiv_res (h : V ≤ U) (ω : ⋀[AffineSections π U]^d Ω[AffineSections π U⁄ℂ]) :
    (forms π d).presheaf.map (homOfLE (show V.val ≤ U.val from h)).op (formsEquiv π d U ω) =
      formsEquiv π d V (pullForm (affineRestriction π h) d ω) := by
  have hw : ω ∈ (⊤ : Submodule (AffineSections π U) _) := Submodule.mem_top
  rw [← span_exact_wedges (AffineSections π U) d] at hw
  induction hw using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨u, rfl⟩ := hw
    rw [pullForm_wedge]
    exact formsEquiv_res_wedge π d h u
  | zero => simp only [map_zero]
  | add _ _ _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul a w _ hw =>
    rw [map_smul, Scheme.Modules.map_smul, hw, pullForm_smul, map_smul]
    rfl

end UniformSkoda.Canonical
