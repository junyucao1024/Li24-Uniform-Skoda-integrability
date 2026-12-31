module

public import UniformSkoda.Proj.Intersection

/-!
# The standard affine cover of projective space as a scheme

Compute the normalized coordinates as sections of Mathlib's `Proj`
and identify the principal open of `Xᵢ / Xⱼ` with the intersection of
two standard opens. All constructions are over the coefficient ring.
-/

public section
noncomputable section

open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace UniformSkoda.ProjectiveScheme
attribute [local instance] MvPolynomial.gradedAlgebra

variable (T : Type*) [CommRing T] {d : ℕ}

theorem affine_standard (i : Fin d) : IsAffineOpen (standard T i) :=
  Proj.isAffineOpen_basicOpen (grading T d) (X i) (mem_one T i) one_pos

theorem iSup_standard : ⨆ i : Fin d, standard T i = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top' (grading T d) X (fun i => ⟨1, mem_one T i⟩)
  refine eq_top_iff.mpr (fun P _ => ?_)
  induction P using MvPolynomial.induction_on with
  | C c => exact Subalgebra.algebraMap_mem _ (constants T d c)
  | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
  | mul_X p i hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem sectionMap_surjective (i : Fin d) : Function.Surjective (sectionMap T i) := by
  have h := (ConcreteCategory.bijective_of_isIso
    (Proj.basicOpenIsoAway (grading T d) (X i) (mem_one T i) one_pos).hom).2
  rw [Proj.basicOpenIsoAway_hom] at h
  exact h.comp (normalize_surjective T i)

@[simp] theorem sectionMap_self (i : Fin d) : sectionMap T i (X i) = 1 := by
  rw [sectionMap, RingHom.comp_apply, normalize_X, ratio_self, map_one]

set_option backward.isDefEq.respectTransparency false in
private theorem preimage_standard (j i : Fin d) :
    (standard T j).ι ⁻¹ᵁ (Space T d).basicOpen (sectionMap T j (X i)) =
      (standard T j).ι ⁻¹ᵁ standard T i := by
  let e := Proj.basicOpenIsoSpec (grading T d) (X j) (mem_one T j) one_pos
  have he : e.hom ≫ Proj.awayι (grading T d) (X j) (mem_one T j) one_pos =
      (standard T j).ι := by
    change e.hom ≫ e.inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
  rw [← Scheme.Opens.toSpecΓ_preimage_basicOpen, ← he, Scheme.Hom.comp_preimage]
  rw [Proj.awayι_preimage_basicOpen _ _ _ (mem_one T i) one_pos]
  change _ = ((standard T j).toSpecΓ ≫ Spec.map (Proj.awayToSection (grading T d) (X j))) ⁻¹ᵁ
    PrimeSpectrum.basicOpen (Away.isLocalizationElem (mem_one T j) (mem_one T i))
  rw [Scheme.Hom.comp_preimage, SpecMap_preimage_basicOpen]
  rw [sectionMap, RingHom.comp_apply, normalize_X]
  unfold ratio Away.isLocalizationElem
  simp only [pow_one]

/-- On `D₊(Xⱼ)`, the principal open of the ratio `Xᵢ/Xⱼ` is
`D₊(Xⱼ) ∩ D₊(Xᵢ)`. -/
theorem basicOpen_ratio (j i : Fin d) :
    (Space T d).basicOpen (sectionMap T j (X i)) = standard T j ⊓ standard T i := by
  have h := congrArg ((standard T j).ι ''ᵁ ·) (preimage_standard T j i)
  rwa [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_eq_right.mpr (Scheme.basicOpen_le _ _)] at h

end UniformSkoda.ProjectiveScheme
