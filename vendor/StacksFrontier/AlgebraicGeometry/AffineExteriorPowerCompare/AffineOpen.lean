-- Adapted to Lean and Mathlib 4.37.1 for Yang Li, Theorem 1.3.
-- Keep the affine comparison, omitting the naturality results for module maps.
module

public import StacksFrontier.AlgebraicGeometry.AffineExteriorPowerCompare.QuasicoherentNatural
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineLocalFree
import StacksCore.Tactic.EgaSgaAttribute

/-! # Exterior powers of quasi-coherent modules on affine opens -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open SheafOfModules.GradedAlgebra (IsExteriorAlgebra SquareZero UnitalHom)

universe u

namespace Stacks.AffineExteriorPower

/-! ### The exterior power of a linear equivalence -/

/-- The degree-`n` exterior power of a linear equivalence. -/
def exteriorPowerCongr {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (e : M ≃ₗ[R] N) (n : ℕ) :
    ⋀[R]^n M ≃ₗ[R] ⋀[R]^n N where
  toFun := exteriorPower.map n e.toLinearMap
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := exteriorPower.map n e.symm.toLinearMap
  left_inv x := by simp [← LinearMap.comp_apply, ← exteriorPower.map_comp]
  right_inv x := by simp [← LinearMap.comp_apply, ← exteriorPower.map_comp]

/-- `Stacks.AffineExteriorPower.exteriorPowerCongr e n` acts as `exteriorPower.map n e`. -/
@[simp] theorem exteriorPowerCongr_apply {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (e : M ≃ₗ[R] N) (n : ℕ)
    (x : ⋀[R]^n M) : exteriorPowerCongr e n x = exteriorPower.map n e.toLinearMap x := rfl

/-! ### The sections over an affine open as global sections on its spectrum -/

variable {X : Scheme.{u}} {U : X.Opens}

/-- **The sections of a module over an affine open are the global sections of its restriction
to `Spec Γ(X, U)`.** -/
def restrictΓIso (F : X.Modules) (hU : IsAffineOpen U) :
    moduleSpecΓFunctor.obj ((Scheme.Modules.restrictFunctor hU.fromSpec).obj F) ≅
      ModuleCat.of Γ(X, U) Γ(F, U) :=
  (Stacks.Modules.restrictFromSpecSectionsEquiv F hU).toModuleIso

/-- The comparison `Stacks.AffineExteriorPower.restrictΓIso` is natural in the module. -/
theorem restrictΓIso_natural {F G : X.Modules} (φ : F ⟶ G) (hU : IsAffineOpen U) :
    moduleSpecΓFunctor.map ((Scheme.Modules.restrictFunctor hU.fromSpec).map φ) ≫
        (restrictΓIso G hU).hom =
      (restrictΓIso F hU).hom ≫ ModuleCat.ofHom (Scheme.Modules.sectionsLinearMap φ U) := by
  ext x
  exact (congr($(φ.mapPresheaf.naturality
    (eqToHom (Stacks.Modules.image_top_fromSpec hU).symm).op) x)).symm

/-- **The sections of a module over an affine open are the global sections of its inverse image
along `Spec Γ(X, U) ⟶ X`.** -/
def pullbackFromSpecΓIso (F : X.Modules) (hU : IsAffineOpen U) :
    moduleSpecΓFunctor.obj ((Scheme.Modules.pullback hU.fromSpec).obj F) ≅
      ModuleCat.of Γ(X, U) Γ(F, U) :=
  moduleSpecΓFunctor.mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app F).symm ≪≫
    restrictΓIso F hU

/-- The forward map of `Stacks.AffineExteriorPower.pullbackFromSpecΓIso` is the composite of its
two factors. -/
theorem pullbackFromSpecΓIso_hom (F : X.Modules) (hU : IsAffineOpen U) :
    (pullbackFromSpecΓIso F hU).hom =
      moduleSpecΓFunctor.map
          ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app F) ≫
        (restrictΓIso F hU).hom :=
  rfl

/-- **The comparison of `Stacks.AffineExteriorPower.pullbackFromSpecΓIso` is natural in the
module.** -/
theorem pullbackFromSpecΓIso_natural {F G : X.Modules} (φ : F ⟶ G) (hU : IsAffineOpen U) :
    moduleSpecΓFunctor.map ((Scheme.Modules.pullback hU.fromSpec).map φ) ≫
        (pullbackFromSpecΓIso G hU).hom =
      (pullbackFromSpecΓIso F hU).hom ≫
        ModuleCat.ofHom (Scheme.Modules.sectionsLinearMap φ U) := by
  rw [pullbackFromSpecΓIso_hom, pullbackFromSpecΓIso_hom, ← Functor.map_comp_assoc,
    (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.naturality φ,
    Functor.map_comp_assoc, restrictΓIso_natural φ hU, Category.assoc]

/-! ### The exterior power comparison on an affine open -/

/-- The degree-`n` piece of a sheaf of graded algebras on a scheme, read as a sheaf of modules on
that scheme. -/
abbrev pieceModules (E : SheafOfModules.GradedAlgebra.{u, u}
      (Stacks.RingedSpace.structureRingSheaf X.toRingedSpace)) (n : ℤ) :
    X.Modules :=
  E.piece n

/-- The inverse image of a quasi-coherent module along `Spec Γ(X, U) ⟶ X` is quasi-coherent. -/
instance isQuasicoherent_pullback_fromSpec (F : X.Modules) [F.IsQuasicoherent]
    (hU : IsAffineOpen U) :
    ((Scheme.Modules.pullback hU.fromSpec).obj F).IsQuasicoherent :=
  Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _

section ExteriorPower

variable (F : X.Modules) (hU : IsAffineOpen U)

/-- The inverse image along `Spec Γ(X, U) ⟶ X` of the degree-`n` piece of an exterior algebra of
`F` is the degree-`n` exterior power of the inverse image of `F`. -/
def exteriorPowerFromSpecIso
    {E : SheafOfModules.GradedAlgebra.{u, u}
      (Stacks.RingedSpace.structureRingSheaf X.toRingedSpace)} {gen : F ⟶ E.piece 1}
    (hE : IsExteriorAlgebra E gen) (n : ℤ) :
    (Scheme.Modules.pullback hU.fromSpec).obj (E.piece n) ≅
      Scheme.Modules.exteriorPower ((Scheme.Modules.pullback hU.fromSpec).obj F) n :=
  Stacks.PullbackExteriorAlgebra.pieceIso hU.fromSpec.toLRSHom.toShHom E hE
    (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _).1
    (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) n

variable [F.IsQuasicoherent]

/-- **The sections over an affine open of the degree-`n` piece of an exterior algebra of a
quasi-coherent module are the degree-`n` exterior power of its sections**:

`Γ(⋀ⁿ F, U) ≅ ⋀ⁿ_{Γ(X, U)} Γ(F, U)`. -/
@[ega "IV 16.6.1" "partial"]
def affineOpenExteriorPowerΓIso
    {E : SheafOfModules.GradedAlgebra.{u, u}
      (Stacks.RingedSpace.structureRingSheaf X.toRingedSpace)} {gen : F ⟶ E.piece 1}
    (hE : IsExteriorAlgebra E gen) (n : ℕ) :
    ModuleCat.of Γ(X, U) Γ(pieceModules E (n : ℤ), U) ≅
      ModuleCat.of Γ(X, U) (⋀[Γ(X, U)]^n Γ(F, U)) :=
  (pullbackFromSpecΓIso (E.piece (n : ℤ)) hU).symm ≪≫
    moduleSpecΓFunctor.mapIso (exteriorPowerFromSpecIso F hU hE (n : ℤ)) ≪≫
    quasicoherentExteriorPowerΓIso ((Scheme.Modules.pullback hU.fromSpec).obj F)
      (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) n ≪≫
    (exteriorPowerCongr (pullbackFromSpecΓIso F hU).toLinearEquiv n).toModuleIso

end ExteriorPower

end Stacks.AffineExteriorPower

end
