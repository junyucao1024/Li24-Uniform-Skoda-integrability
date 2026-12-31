module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import UniformSkoda.Forms.Original
import Mathlib.Tactic

/-!
# A generating differential form on the whole complex scheme

Li §1 gives the canonical form on the original family over the
punctured base. We specify it on all affine open sets, before making
any choice of a parameter, a smaller base, or a projective embedding.
Restriction to an open subscheme uses the structure sheaf isomorphisms
over the images of its affine opens.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace UniformSkoda.ProjectiveScheme

variable {X Y : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) {n : ℕ}

/-- Sections of the structure sheaf. The structural morphism is recorded
so that the scalar action is determined by the type of the ring. -/
abbrev AffineSections (_π : X ⟶ Spec (.of ℂ)) (U : X.affineOpens) : Type := Γ(X, U.val)

/-- The homomorphism corresponding to the structure map on the affine open. -/
@[expose] def affineScalars (U : X.affineOpens) : CommRingCat.of ℂ ⟶ Γ(X, U.val) :=
  Spec.preimage (U.property.fromSpec ≫ π)

theorem spec_affineScalars (U : X.affineOpens) :
    Spec.map (affineScalars π U) = U.property.fromSpec ≫ π :=
  Spec.map_preimage _

/-- The complex algebra structure on the sections over an affine open. -/
@[expose, instance_reducible] def affineSectionAlgebra (U : X.affineOpens) :
    Algebra ℂ (AffineSections π U) :=
  (affineScalars π U).hom.toAlgebra

attribute [local instance] affineSectionAlgebra

theorem affineScalars_restrict {U V : X.affineOpens} (h : V ≤ U) :
    affineScalars π U ≫ X.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op =
      affineScalars π V := by
  apply Spec.map_injective
  rw [Spec.map_comp, spec_affineScalars, spec_affineScalars]
  exact IsAffineOpen.map_fromSpec_assoc U.property V.property _ π

/-- Restriction of regular functions to a smaller affine open. -/
@[expose] def affineRestriction {U V : X.affineOpens} (h : V ≤ U) :
    AffineSections π U →ₐ[ℂ] AffineSections π V where
  __ := (X.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op).hom
  commutes' c := ConcreteCategory.congr_hom (affineScalars_restrict π h) c

/-- A global generating form given on the affine basis of the original
scheme, in the exterior powers of its absolute Kähler modules over ℂ. -/
structure GlobalGenerator (π : X ⟶ Spec (.of ℂ)) (n : ℕ) where
  /-- One exterior form on each affine open of the scheme. -/
  form : ∀ U : X.affineOpens, ⋀[AffineSections π U]^n Ω[AffineSections π U⁄ℂ]
  /-- Each form generates the indicated exterior power. -/
  generates : ∀ U, Submodule.span (AffineSections π U) {form U} = ⊤
  /-- Agreement under all inclusions of affine opens. -/
  restrict_form : ∀ {U V : X.affineOpens} (h : V ≤ U),
    pullForm (affineRestriction π h) n (form U) = form V

variable (g : Y ⟶ X) [IsOpenImmersion g]

/-- An affine open of an open subscheme viewed in the ambient scheme. -/
@[expose] def affineImage (U : Y.affineOpens) : X.affineOpens :=
  ⟨g ''ᵁ U.val, U.property.image_of_isOpenImmersion g⟩

theorem affineImage_mono {U V : Y.affineOpens} (h : V ≤ U) :
    affineImage g V ≤ affineImage g U :=
  g.image_mono h

/-- The isomorphism on sections of an open immersion respects the
scalar actions defined by the two structure maps. -/
theorem affineScalars_image (U : Y.affineOpens) :
    affineScalars π (affineImage g U) ≫ (g.appIso U.val).hom =
      affineScalars (g ≫ π) U := by
  apply Spec.map_injective
  erw [Spec.map_comp, spec_affineScalars, spec_affineScalars, Scheme.Hom.appIso_hom']
  exact IsAffineOpen.SpecMap_appLE_fromSpec_assoc g (affineImage g U).property U.property _ π

/-- The ordinary isomorphism on section rings along an open immersion,
now as a complex algebra equivalence. -/
@[expose] def affineImageEquiv (U : Y.affineOpens) :
    AffineSections π (affineImage g U) ≃ₐ[ℂ] AffineSections (g ≫ π) U :=
  AlgEquiv.ofCommutes (g.appIso U.val).commRingCatIsoToRingEquiv
    (fun c => ConcreteCategory.congr_hom (affineScalars_image π g U) c)

/-- The image isomorphisms commute with restriction to every smaller
affine open, including affine opens which are not distinguished. -/
theorem affineImageEquiv_naturality {U V : Y.affineOpens} (h : V ≤ U) :
    (affineRestriction (g ≫ π) h).comp (affineImageEquiv π g U).toAlgHom =
      (affineImageEquiv π g V).toAlgHom.comp (affineRestriction π (affineImage_mono g h)) := by
  apply AlgHom.ext
  intro x
  exact ConcreteCategory.congr_hom
    (g.appIso_hom_naturality (homOfLE (show V.val ≤ U.val from h)).op).symm x

variable {π}

/-- Restrict a global generator to any open subscheme, retaining all
affine opens and the induced structural morphism of that subscheme. -/
@[expose] def GlobalGenerator.pullback (η : GlobalGenerator π n)
    (g : Y ⟶ X) [IsOpenImmersion g] : GlobalGenerator (g ≫ π) n where
  form U := pullForm (affineImageEquiv π g U).toAlgHom n (η.form (affineImage g U))
  generates U := pullForm_generates (affineImageEquiv π g U) (η.generates (affineImage g U))
  restrict_form h := by
    rw [pullForm_comp, affineImageEquiv_naturality, ← pullForm_comp, η.restrict_form]

end UniformSkoda.ProjectiveScheme
