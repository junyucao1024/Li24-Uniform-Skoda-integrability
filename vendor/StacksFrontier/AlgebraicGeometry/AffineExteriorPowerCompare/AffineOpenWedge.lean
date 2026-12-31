-- Adapted to Lean and Mathlib 4.37.1 for Yang Li, Theorem 1.3.
-- Keep the ordered product and pure wedge formulas, omitting multiplication of two forms.
module

public import StacksFrontier.AlgebraicGeometry.AffineExteriorPowerCompare.AffineOpen
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.TildeTensorComparison

/-! # The affine exterior power comparison evaluated on pure wedges -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace Stacks.PullbackExteriorAlgebra

open RingedSpaceModuleAdjunction Stacks.RingedSpace SheafOfModules.GradedAlgebra

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y))
  {M : SheafOfModules.{u} (structureRingSheaf Y)} {ι : M ⟶ A.piece 1}
  {B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X)}
  {κ : (pullbackFunctor f).obj M ⟶ B.piece 1}
  (hA : IsExteriorAlgebra A ι) (hκ : SquareZero κ)

/-- The comparison morphism `f^*(A_n) ⟶ B_n` carries the pullback of an ordered product of
degree-one generators to the ordered product of the degree-one generators of `B` at the pulled
back sections. -/
theorem comparisonHom_homogeneousProd (U : (Opens Y.carrier)ᵒᵖ) (n : ℕ)
    (s : Fin n → M.val.obj U) :
    (comparisonHom f A hA hκ n).val.app ((opensMap f).op.obj U)
        (pullbackUnit f (A.piece n) U
          (A.toPresheafGradedAlgebra.homogeneousProd U n fun i => ι.val.app U (s i))) =
      B.toPresheafGradedAlgebra.homogeneousProd ((opensMap f).op.obj U) n
        fun i => κ.val.app ((opensMap f).op.obj U) (pullbackUnit f M U (s i)) := by
  induction n with
  | zero => exact comparisonHom_one f A hA hκ U
  | succ n ih =>
    refine (comparisonHom_mul f A hA hκ (n : ℤ) 1 U _ _).trans ?_
    rw [ih fun i => s i.castSucc, comparisonHom_generator]
    rfl

end Stacks.PullbackExteriorAlgebra

namespace Stacks.AffineExteriorPower

open SheafOfModules.GradedAlgebra (IsExteriorAlgebra UnitalHom)
open Stacks.AlgebraicGeometry.AffineBaseChangeLocality (tildeΓIso)

section Quasicoherent

variable {R : CommRingCat.{u}} (F : (Spec R).Modules) [F.IsQuasicoherent]

/-- **The quasi-coherent comparison on a wedge of global sections.** The inverse of
`Γ(Spec R, ⋀ⁿ F) ≅ ⋀ⁿ_R Γ(Spec R, F)` carries `t₁ ∧ ⋯ ∧ tₙ` to the ordered product of the
degree-one generators at the `tᵢ`. -/
theorem quasicoherentExteriorPowerΓIso_inv_ιMulti
    {E : SheafOfModules.GradedAlgebra.{u} (Spec R).ringCatSheaf} {gen : F ⟶ E.piece 1}
    (hE : E.IsExteriorAlgebra gen) (n : ℕ) (t : Fin n → ↥(moduleSpecΓFunctor.obj F)) :
    (quasicoherentExteriorPowerΓIso F hE n).inv.hom (exteriorPower.ιMulti ↥R n t) =
      E.toPresheafGradedAlgebra.homogeneousProd (specGlobalOpen R) n
        (fun i => gen.val.app (specGlobalOpen R) (t i)) := by
  rw [quasicoherentExteriorPowerΓIso_inv_eq, ModuleCat.hom_comp, LinearMap.comp_apply,
    exteriorPowerΓIso_inv_ιMulti]
  refine (UnitalHom.app_homogeneousProd
    ((specTildeAlgebras R (moduleSpecΓFunctor.obj F)).exterior_isExteriorAlgebra.isUniversal.desc
      E ((tildeΓIso F).hom ≫ gen) (isExteriorAlgebra_tildeΓ hE).1) (specGlobalOpen R) n _).trans ?_
  refine congrArg (E.toPresheafGradedAlgebra.homogeneousProd (specGlobalOpen R) n)
    (funext fun i => ?_)
  have h := congrArg (fun k : (tilde (moduleSpecΓFunctor.obj F) : (Spec R).Modules) ⟶ E.piece 1 =>
      k.val.app (specGlobalOpen R) ((tilde.toOpen (moduleSpecΓFunctor.obj F) ⊤).hom (t i)))
    (SheafOfModules.GradedAlgebra.IsUniversal.desc_extends
      (specTildeAlgebras R (moduleSpecΓFunctor.obj F)).exterior_isExteriorAlgebra.isUniversal
      E ((tildeΓIso F).hom ≫ gen) (isExteriorAlgebra_tildeΓ hE).1)
  refine h.trans ?_
  exact congrArg (gen.val.app (specGlobalOpen R)) (TildeTensor.toOpen_fromTildeΓ_app_top F (t i))

end Quasicoherent

section AffineOpen

variable {X : Scheme.{u}} {U : X.Opens} (F : X.Modules) (hU : IsAffineOpen U)

/-- The inverse of the comparison of sections of `Stacks.AffineExteriorPower.pullbackFromSpecΓIso`
is the pullback of a section along `Spec Γ(X, U) ⟶ X`. -/
theorem pullbackFromSpecΓIso_inv_apply
    (h : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U) (s : Γ(F, U)) :
    (pullbackFromSpecΓIso F hU).inv.hom s =
      Scheme.Modules.pullbackSection hU.fromSpec F U ⊤ h s := by
  change ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).hom.app F).val.app (op ⊤)
    ((Stacks.Modules.restrictFromSpecSectionsEquiv F hU).symm s) = _
  rw [restrictFunctorIsoPullback_hom_app_pullbackSection F hU h]
  congr 1
  rw [affineSectionsLinearEquiv_eq_map F hU (Stacks.Modules.image_top_fromSpec hU)]
  exact (Stacks.Modules.restrictFromSpecSectionsEquiv F hU).apply_symm_apply s

variable {E : SheafOfModules.GradedAlgebra.{u, u}
    (Stacks.RingedSpace.structureRingSheaf X.toRingedSpace)} {gen : F ⟶ E.piece 1}
  (hE : IsExteriorAlgebra E gen)

/-- Tag 01CI on an affine open, on the pullback of an ordered product of degree-one generators:
it is the ordered product of the degree-one generators of the exterior algebra of the inverse
image at the pulled-back sections. -/
theorem exteriorPowerFromSpecIso_hom_pullbackSection (n : ℕ)
    (h : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U) (s : Fin n → Γ(F, U)) :
    (exteriorPowerFromSpecIso F hU hE (n : ℤ)).hom.val.app (op ⊤)
        (Scheme.Modules.pullbackSection hU.fromSpec (pieceModules E (n : ℤ)) U ⊤ h
          (E.toPresheafGradedAlgebra.homogeneousProd (op U) n
            fun i => gen.val.app (op U) (s i))) =
      (Scheme.Modules.exteriorAlgebra
          ((Scheme.Modules.pullback hU.fromSpec).obj F)).toPresheafGradedAlgebra.homogeneousProd
        (op ⊤) n fun i => (Scheme.Modules.exteriorGenerator
          ((Scheme.Modules.pullback hU.fromSpec).obj F)).val.app (op ⊤)
            (Scheme.Modules.pullbackSection hU.fromSpec F U ⊤ h (s i)) := by
  refine (PresheafOfModules.naturality_apply (exteriorPowerFromSpecIso F hU hE (n : ℤ)).hom.val
    (homOfLE h).op _).trans ?_
  refine (congrArg _ (Stacks.PullbackExteriorAlgebra.comparisonHom_homogeneousProd
    hU.fromSpec.toLRSHom.toShHom E hE _ (op U) n s)).trans ?_
  refine ((Scheme.Modules.exteriorAlgebra ((Scheme.Modules.pullback hU.fromSpec).obj
    F)).toPresheafGradedAlgebra.homogeneousProd_naturality (homOfLE h).op n _).trans ?_
  refine congrArg ((Scheme.Modules.exteriorAlgebra ((Scheme.Modules.pullback hU.fromSpec).obj
    F)).toPresheafGradedAlgebra.homogeneousProd (op ⊤) n) (funext fun i => ?_)
  exact (PresheafOfModules.naturality_apply (Scheme.Modules.exteriorGenerator
    ((Scheme.Modules.pullback hU.fromSpec).obj F)).val (homOfLE h).op _).symm

variable [F.IsQuasicoherent]

/-- **The comparison `Γ(⋀ⁿ F, U) ≅ ⋀ⁿ_{Γ(X, U)} Γ(F, U)` on an ordered product of degree-one
generators**: it is the wedge of the sections. -/
theorem affineOpenExteriorPowerΓIso_hom_homogeneousProd (n : ℕ) (s : Fin n → Γ(F, U)) :
    (affineOpenExteriorPowerΓIso F hU hE n).hom.hom
        (E.toPresheafGradedAlgebra.homogeneousProd (op U) n
          fun i => gen.val.app (op U) (s i)) =
      exteriorPower.ιMulti Γ(X, U) n s := by
  have h : (⊤ : (Spec Γ(X, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
  have h12 := (congrArg ((exteriorPowerFromSpecIso F hU hE (n : ℤ)).hom.val.app (op ⊤))
    (pullbackFromSpecΓIso_inv_apply (pieceModules E (n : ℤ)) hU h
      (E.toPresheafGradedAlgebra.homogeneousProd (op U) n
          fun i => gen.val.app (op U) (s i)))).trans
    (exteriorPowerFromSpecIso_hom_pullbackSection F hU hE n h s)
  have h3 := quasicoherentExteriorPowerΓIso_inv_ιMulti ((Scheme.Modules.pullback hU.fromSpec).obj F)
    (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) n
    (fun i => Scheme.Modules.pullbackSection hU.fromSpec F U ⊤ h (s i))
  refine (congrArg (fun y => exteriorPowerCongr (pullbackFromSpecΓIso F hU).toLinearEquiv n
    ((quasicoherentExteriorPowerΓIso ((Scheme.Modules.pullback hU.fromSpec).obj F)
      (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) n).hom.hom y))
    (h12.trans h3.symm)).trans ?_
  refine (congrArg (exteriorPowerCongr (pullbackFromSpecΓIso F hU).toLinearEquiv n)
    (congrArg (fun k => ModuleCat.Hom.hom k _)
      (quasicoherentExteriorPowerΓIso ((Scheme.Modules.pullback hU.fromSpec).obj F)
        (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) n).inv_hom_id)).trans ?_
  refine (exteriorPower.map_apply_ιMulti _ _).trans
    (congrArg (exteriorPower.ιMulti Γ(X, U) n) (funext fun i => ?_))
  refine (congrArg (pullbackFromSpecΓIso F hU).hom.hom
    (pullbackFromSpecΓIso_inv_apply F hU h (s i)).symm).trans ?_
  exact congrArg (fun k => ModuleCat.Hom.hom k (s i)) (pullbackFromSpecΓIso F hU).inv_hom_id

/-- **The comparison `Γ(⋀ⁿ F, U) ≅ ⋀ⁿ_{Γ(X, U)} Γ(F, U)` on a wedge**: its inverse carries
`s₁ ∧ ⋯ ∧ sₙ` to the ordered product, in `E`, of the degree-one generators at the `sᵢ`. -/
theorem affineOpenExteriorPowerΓIso_inv_ιMulti (n : ℕ) (s : Fin n → Γ(F, U)) :
    (affineOpenExteriorPowerΓIso F hU hE n).inv.hom (exteriorPower.ιMulti Γ(X, U) n s) =
      E.toPresheafGradedAlgebra.homogeneousProd (op U) n
        fun i => gen.val.app (op U) (s i) := by
  rw [← affineOpenExteriorPowerΓIso_hom_homogeneousProd F hU hE n s]
  exact congrArg (fun k => ModuleCat.Hom.hom k _)
    (affineOpenExteriorPowerΓIso F hU hE n).hom_inv_id

/-- The comparison in degree zero carries the unit section of `E` to the empty wedge. -/
theorem affineOpenExteriorPowerΓIso_hom_one :
    (affineOpenExteriorPowerΓIso F hU hE 0).hom.hom (E.one.eval (op U)) =
      exteriorPower.ιMulti Γ(X, U) 0 Fin.elim0 :=
  affineOpenExteriorPowerΓIso_hom_homogeneousProd F hU hE 0 Fin.elim0

end AffineOpen

end Stacks.AffineExteriorPower

end
