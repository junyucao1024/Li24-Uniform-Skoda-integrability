module

public import UniformSkoda.Proj.GlobalFormSections
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.Tactic

/-!
# The canonical form on an open subscheme of the complex affine line

Li §1, a concrete example of the generating form on the original
scheme. On each affine open the restriction of the coordinate has
differential `dT`. Étale base change for Kähler differentials identifies
the first exterior power with the section ring, carrying `dT` to one.
The coordinate and its differential commute with arbitrary affine
restrictions, including those outside a chosen affine cover.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory KaehlerDifferential
open UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Examples.Point

attribute [local instance] affineSectionAlgebra

/-- The structure morphism of the complex affine line. -/
abbrev lineStructure : Spec (.of (Polynomial ℂ)) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))

section Algebra

variable (A : Type) [CommRing A] [Algebra ℂ A] [Algebra (Polynomial ℂ) A]
    [IsScalarTower ℂ (Polynomial ℂ) A] [Algebra.FormallyEtale (Polynomial ℂ) A]

/-- On any formally étale algebra over the line, the first exterior
power of absolute differentials over the complex numbers is free of
rank one. -/
@[expose] def lineFormEquiv : (⋀[A]^1 Ω[A⁄ℂ]) ≃ₗ[A] A :=
  (exteriorPower.oneEquiv A Ω[A⁄ℂ]).trans
    ((tensorKaehlerEquivOfFormallyEtale ℂ (Polynomial ℂ) A).symm.trans
      ((LinearEquiv.baseChange (Polynomial ℂ) A _ _ (polynomialEquiv ℂ)).trans
        (Algebra.TensorProduct.rid (Polynomial ℂ) A A).toLinearEquiv))

theorem lineFormEquiv_dT :
    lineFormEquiv A (exteriorPower.ιMulti A 1
      (fun _ => D ℂ A (algebraMap (Polynomial ℂ) A Polynomial.X))) = 1 := by
  simp [lineFormEquiv, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- Generation also holds for the zero section ring of the empty open. -/
theorem line_dT_generates :
    Submodule.span A {(exteriorPower.ιMulti A 1
      (fun _ => D ℂ A (algebraMap (Polynomial ℂ) A Polynomial.X)))} = ⊤ := by
  refine top_unique fun y _ => Submodule.mem_span_singleton.mpr ⟨lineFormEquiv A y, ?_⟩
  apply (lineFormEquiv A).injective
  rw [map_smul, lineFormEquiv_dT, smul_eq_mul, mul_one]

end Algebra

variable {Z : Scheme.{0}} (e : Z ⟶ Spec (.of (Polynomial ℂ)))

/-- The homomorphism on the polynomial ring corresponding to the map
from a given affine open to the line. -/
@[expose] def lineRingMap (U : Z.affineOpens) :
    CommRingCat.of (Polynomial ℂ) ⟶ Γ(Z, U.val) :=
  Spec.preimage (U.property.fromSpec ≫ e)

theorem lineRingMap_scalars (U : Z.affineOpens) :
    affineScalars (e ≫ lineStructure) U =
      CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)) ≫ lineRingMap e U := by
  apply Spec.map_injective
  rw [spec_affineScalars, Spec.map_comp, lineRingMap, Spec.map_preimage, Category.assoc]

theorem lineRingMap_restrict {U V : Z.affineOpens} (h : V ≤ U) :
    lineRingMap e U ≫ Z.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op =
      lineRingMap e V := by
  apply Spec.map_injective
  rw [Spec.map_comp, lineRingMap, lineRingMap, Spec.map_preimage, Spec.map_preimage]
  exact IsAffineOpen.map_fromSpec_assoc U.property V.property _ e

/-- The restriction of the line coordinate to an affine open. -/
@[expose] def lineParameter (U : Z.affineOpens) :
    AffineSections (e ≫ lineStructure) U :=
  (lineRingMap e U).hom Polynomial.X

theorem lineParameter_restrict {U V : Z.affineOpens} (h : V ≤ U) :
    affineRestriction (e ≫ lineStructure) h (lineParameter e U) = lineParameter e V :=
  ConcreteCategory.congr_hom (lineRingMap_restrict e h) Polynomial.X

/-- The absolute one-form in the coordinate on an affine open. -/
@[expose] def lineForm (U : Z.affineOpens) :
    ⋀[AffineSections (e ≫ lineStructure) U]^1 Ω[AffineSections (e ≫ lineStructure) U⁄ℂ] :=
  exteriorPower.ιMulti _ 1 (fun _ => D ℂ _ (lineParameter e U))

theorem lineForm_restrict {U V : Z.affineOpens} (h : V ≤ U) :
    pullForm (affineRestriction (e ≫ lineStructure) h) 1 (lineForm e U) = lineForm e V := by
  unfold lineForm
  rw [pullForm_wedge _ (fun _ : Fin 1 => lineParameter e U), lineParameter_restrict]

theorem lineForm_generates [Etale e] (U : Z.affineOpens) :
    Submodule.span (AffineSections (e ≫ lineStructure) U) {lineForm e U} = ⊤ := by
  let A := AffineSections (e ≫ lineStructure) U
  let : Algebra (Polynomial ℂ) A := (lineRingMap e U).hom.toAlgebra
  have : IsScalarTower ℂ (Polynomial ℂ) A :=
    IsScalarTower.of_algebraMap_eq fun c => ConcreteCategory.congr_hom (lineRingMap_scalars e U) c
  have he : Etale (Spec.map (lineRingMap e U)) := by
    rw [lineRingMap, Spec.map_preimage]
    have : IsOpenImmersion U.property.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.property
    exact Etale.etale_comp U.property.fromSpec e
  have : Algebra.Etale (Polynomial ℂ) A :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp he)
  exact line_dT_generates A

/-- Pulling the coordinate differential back along an étale map to the
line gives a global generator of the canonical bundle. -/
@[expose] def etaleLineGenerator [Etale e] : GlobalGenerator (e ≫ lineStructure) 1 where
  form := lineForm e
  generates := lineForm_generates e
  restrict_form := lineForm_restrict e

/-- In particular, this gives the canonical form on the original
punctured affine line in the constant point family. -/
@[expose] def lineGenerator [IsOpenImmersion e] :
    GlobalGenerator (e ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))) 1 :=
  etaleLineGenerator e

end UniformSkoda.Examples.Point
