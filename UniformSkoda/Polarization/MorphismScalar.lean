module

public import UniformSkoda.Polarization.Coordinates
public import UniformSkoda.Proj.GlobalFormSections

/-!
# Scalars on arbitrary open sets of a complex scheme

The coordinate ratios of a polarization are functions on opens which
need not be affine. The complex scalar map on each such open comes
from the given structure map and commutes with all restrictions.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Polarization

variable {X : Scheme.{0}} (σ : X ⟶ ground)

/-- The scalar homomorphism on the structure sheaf over an open set. -/
@[expose] def scalar (V : X.Opens) : ℂ →+* Γ(X, V) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ σ.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom

theorem res_scalar {U V : X.Opens} (h : U ≤ V) (z : ℂ) :
    res h (scalar σ V z) = scalar σ U z := by
  have he : (Scheme.ΓSpecIso (.of ℂ)).inv ≫ σ.appTop ≫
      X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op ≫ X.presheaf.map (homOfLE h).op =
      CommRingCat.ofHom (scalar σ U) := by
    rw [← X.presheaf.map_comp]
    rfl
  exact ConcreteCategory.congr_hom he z

/-- The morphism defined by the scalar homomorphism agrees with the
restriction of the structure morphism. -/
@[reassoc] theorem toSpecΓ_scalar (V : X.Opens) :
    V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (scalar σ V)) = V.ι ≫ σ := by
  rw [scalar, CommRingCat.ofHom_hom, Spec.map_comp, Spec.map_comp, Category.assoc,
    Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc, ← Category.assoc X.toSpecΓ,
    ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- The canonical map to the spectrum of sections detects homomorphisms
into that ring, including for nonaffine opens. -/
theorem toSpecΓ_specMap_injective (V : X.Opens) (R : CommRingCat) :
    Function.Injective (fun f : R ⟶ Γ(X, V) => V.toSpecΓ ≫ Spec.map f) := by
  intro f g h
  have he := congrArg (fun a : V.toScheme ⟶ Spec R =>
    (Scheme.ΓSpecIso R).inv ≫ a.appTop ≫ V.topIso.hom) h
  simpa only [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← Scheme.ΓSpecIso_inv_naturality_assoc,
    Iso.inv_hom_id_assoc] using he

theorem scalar_of_affine (V : X.affineOpens) :
    scalar σ V.val = (affineScalars σ V).hom := by
  have he : CommRingCat.ofHom (scalar σ V.val) = affineScalars σ V := by
    apply toSpecΓ_specMap_injective
    dsimp only
    rw [toSpecΓ_scalar, spec_affineScalars]
    exact (IsAffineOpen.toSpecΓ_fromSpec_assoc V.property σ).symm
  exact congrArg CommRingCat.Hom.hom he

end UniformSkoda.Polarization
