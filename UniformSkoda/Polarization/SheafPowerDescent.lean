module

public import StacksFrontier.AlgebraicGeometry.SheafDescent.Basic
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# Sheafifying a local frame

An Axiom Stacks `Trivialization` on a presheaf is already an isomorphism
with the structure sheaf on the slice over its domain. The unit of module
sheafification is therefore bijective on every smaller open. The proof
of `bijective_unit` adapts the slice argument in Axiom Stacks,
`Stacks.Sites.bijective_toSheafify_app_of_isSheaf_comp` in
`AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleAssociatedModuleSucc.lean`
(Apache 2.0), to the module sheafification unit of `Stacks.SheafOfModules.Tensor`.
-/

public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open Stacks.SheafDescent Stacks.SheafOfModules.TensorSheafification
open Stacks.SheafOfModules.Tensor

namespace UniformSkoda.Polarization.Sheaf

variable {X : Scheme.{0}} {U V W : X.Opens}
variable {P : PresheafOfModules.{0} (structureRingPresheaf X.presheaf)}

/-- On the slice of a trivializing open, the underlying presheaf is a sheaf. -/
theorem isSheaf_over (T : Trivialization X.presheaf P U) :
    Presheaf.IsSheaf ((Opens.grothendieckTopology X).over U)
      ((Over.forget U).op ⋙ P.presheaf) := by
  let E := ((SheafOfModules.unit X.ringCatSheaf).over U).val.presheaf
  let e : (Over.forget U).op ⋙ P.presheaf ≅ E :=
    NatIso.ofComponents (fun Y =>
      AddEquiv.toAddCommGrpIso (T.θ Y.unop.left Y.unop.hom).toAddEquiv)
        fun {Y Z} f => ConcreteCategory.hom_ext _ _ fun m => by
          have h := T.θ_naturality Y.unop.hom f.unop.left m
          rw [Over.w f.unop] at h
          exact h
  exact (Presheaf.isSheaf_of_iso_iff e).2 ((SheafOfModules.unit X.ringCatSheaf).over U).isSheaf

/-- The canonical map to the underlying presheaf of the module sheafification. -/
abbrev unitMap (P : PresheafOfModules.{0} (structureRingPresheaf X.presheaf)) :
    P ⟶ ((sheafification X.sheaf).obj P).val :=
  (sheafificationForgetAdjunction X.sheaf).unit.app P

/-- The sheafification unit is bijective on every open carrying a frame. -/
theorem bijective_unit (T : Trivialization X.presheaf P U) (h : W ⟶ U) :
    Function.Bijective ((unitMap P).app (op W)).hom := by
  let J := Opens.grothendieckTopology X
  let F := Over.forget U
  let a := (PresheafOfModules.toPresheaf _).map (unitMap P)
  have ha : J.W a := W_sheafificationForgetAdjunction_unit_app X.sheaf P
  have := ha.isLocallyInjective
  have := ha.isLocallySurjective
  let f : (⟨F.op ⋙ P.presheaf, isSheaf_over T⟩ : CategoryTheory.Sheaf (J.over U) AddCommGrpCat) ⟶
      ⟨_, (((sheafification X.sheaf).obj P).over U).isSheaf⟩ :=
    ObjectProperty.homMk (Functor.whiskerLeft F.op a)
  have : IsIso f := (CategoryTheory.Sheaf.isLocallyBijective_iff_isIso f).1
    ⟨Presheaf.isLocallyInjective_whisker (J.over U) J F a,
      Presheaf.isLocallySurjective_whisker (J.over U) J F a⟩
  have : IsIso f.hom := (sheafToPresheaf _ _).map_isIso f
  exact (ConcreteCategory.isIso_iff_bijective (f.hom.app (op (Over.mk h)))).1 inferInstance


/-- A frame of the presheaf gives a frame of its sheafification. -/
def sheafifyFrame (T : Trivialization X.presheaf P U) :
    Trivialization X.presheaf ((sheafification X.sheaf).obj P).val U where
  θ W h :=
    (LinearEquiv.ofBijective _ (bijective_unit T h)).symm.trans (T.θ W h)
  θ_naturality {W W'} h k m := by
    obtain ⟨a, rfl⟩ := (bijective_unit T h).surjective m
    let e := LinearEquiv.ofBijective _ (bijective_unit T h)
    let e' := LinearEquiv.ofBijective _ (bijective_unit T (k ≫ h))
    have he : e' (P.map k.op a) = ((sheafification X.sheaf).obj P).val.map k.op (e a) :=
      PresheafOfModules.naturality_apply (unitMap P) k.op a
    change T.θ W' (k ≫ h) (e'.symm (((sheafification X.sheaf).obj P).val.map k.op (e a))) =
      (structureRingPresheaf X.presheaf).map k.op (T.θ W h (e.symm (e a)))
    rw [← he, e'.symm_apply_apply (P.map k.op a), e.symm_apply_apply a]
    exact T.θ_naturality h k a

/-- Sheafification preserves the coordinates of presheaf sections. -/
theorem sheafifyFrame_apply (T : Trivialization X.presheaf P U) (h : W ⟶ U)
    (a : P.obj (op W)) :
    (sheafifyFrame T).θ W h ((unitMap P).app (op W) a) = T.θ W h a :=
  congrArg (T.θ W h) ((LinearEquiv.ofBijective _ (bijective_unit T h)).symm_apply_apply a)

/-- Sheafification preserves the changes of frame. -/
theorem sheafifyFrame_transition (T : Trivialization X.presheaf P U)
    (T' : Trivialization X.presheaf P V) (h : W ⟶ U) (k : W ⟶ V) :
    (sheafifyFrame T).θ W h ((sheafifyFrame T').basisAt k) = T.θ W h (T'.basisAt k) := by
  have hb : (sheafifyFrame T').basisAt k = (unitMap P).app (op W) (T'.basisAt k) := by
    apply ((sheafifyFrame T').θ W k).injective
    exact ((sheafifyFrame T').θ_basisAt k).trans <|
      ((sheafifyFrame_apply T' k _).trans (T'.θ_basisAt k)).symm
  exact (congrArg ((sheafifyFrame T).θ W h) hb).trans (sheafifyFrame_apply T h _)

end UniformSkoda.Polarization.Sheaf
