module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Point-valued morphisms and affine opens

A morphism into an affine open is determined by its map on sections.
This also characterizes factorizations through a morphism whose
inverse image of that open is affine.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace UniformSkoda.ProjectiveScheme

universe u

variable {Y Z : Scheme.{u}} {U : Y.Opens} {K : CommRingCat.{u}} (hU : IsAffineOpen U)

include hU

/-- Detect a morphism with values in an affine open at the level of rings. -/
theorem exists_affine_point (y : Spec K ⟶ Y) (hy : Set.range y ⊆ U) :
    ∃ φ : Γ(Y, U) ⟶ K, y = Spec.map φ ≫ hU.fromSpec := by
  have he : Set.range y ⊆ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hy
  refine ⟨Spec.preimage (IsOpenImmersion.lift hU.fromSpec y he), ?_⟩
  rw [Spec.map_preimage, IsOpenImmersion.lift_fac]

theorem affine_point_injective :
    Function.Injective (fun φ : Γ(Y, U) ⟶ K => Spec.map φ ≫ hU.fromSpec) :=
  fun _ _ he => Spec.map_injective ((cancel_mono hU.fromSpec).mp he)

theorem range_affine_point (φ : Γ(Y, U) ⟶ K) :
    Set.range (Spec.map φ ≫ hU.fromSpec) ⊆ (U : Set Y) := by
  rw [← hU.range_fromSpec]
  rintro _ ⟨x, rfl⟩
  exact ⟨_, rfl⟩

variable (f : Z ⟶ Y) (hV : IsAffineOpen (f ⁻¹ᵁ U))

/-- Restricting the morphism to affine opens is the spectrum of
its map on sections. -/
theorem fromSpec_comp :
    hV.fromSpec ≫ f = Spec.map (f.app U) ≫ hU.fromSpec := by
  have : IsIso (f ⁻¹ᵁ U).toSpecΓ := by rw [← hV.isoSpec_hom]; infer_instance
  rw [← cancel_epi (f ⁻¹ᵁ U).toSpecΓ, ← Category.assoc, hV.toSpecΓ_fromSpec,
    ← f.appLE_eq_app, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc,
    hU.toSpecΓ_fromSpec, Scheme.Hom.resLE_comp_ι]

include hV in
theorem point_factors_iff (φ : Γ(Y, U) ⟶ K) :
    (∃ z : Spec K ⟶ Z, z ≫ f = Spec.map φ ≫ hU.fromSpec) ↔
      ∃ ψ : Γ(Z, f ⁻¹ᵁ U) ⟶ K, f.app U ≫ ψ = φ := by
  constructor
  · rintro ⟨z, hz⟩
    have hc : Set.range (z ≫ f) ⊆ U := hz.symm ▸ range_affine_point hU φ
    have hm : Set.range z ⊆ (f ⁻¹ᵁ U : Z.Opens) := by
      rintro _ ⟨x, rfl⟩
      exact hc ⟨x, rfl⟩
    obtain ⟨ψ, rfl⟩ := exists_affine_point hV z hm
    rw [Category.assoc, fromSpec_comp hU f hV, ← Category.assoc, ← Spec.map_comp] at hz
    exact ⟨ψ, affine_point_injective hU hz⟩
  · rintro ⟨ψ, rfl⟩
    refine ⟨Spec.map ψ ≫ hV.fromSpec, ?_⟩
    rw [Category.assoc, fromSpec_comp hU f hV, ← Category.assoc, ← Spec.map_comp]

end UniformSkoda.ProjectiveScheme
