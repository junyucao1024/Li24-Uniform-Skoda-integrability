module

public import UniformSkoda.Proj.BaseChangeProjection
public import UniformSkoda.Proj.AffineAway
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Restricting projective space to a principal open of the base

Li §1 works over a punctured curve. For a regular function `s` on its
affine base, the projective space over the localization at `s` embeds
as the inverse image of the principal open `D(s)`. We prove the result
on actual schemes, including the pullback property of the square with
the structural projection.
-/

public section
noncomputable section

open MvPolynomial AlgebraicGeometry CategoryTheory

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {R : Type u} [CommRing R] (s : R) {d : ℕ}

local notation "A" => Localization.Away s
local notation "a" => algebraMap R A

/-- The map of spectra of normalized charts is an open immersion. -/
instance changeAffine_away_openImmersion (i : Fin d) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (changeAffine a i))) := by
  let := (changeAffine a i).toAlgebra
  let : IsLocalization.Away (normalize R i (C s)) (Affine A i) :=
    changeAffine_isLocalization s i
  exact IsOpenImmersion.of_isLocalization (normalize R i (C s))

set_option backward.isDefEq.respectTransparency false in
theorem opensRange_changeAffine_away (i : Fin d) :
    (Spec.map (CommRingCat.ofHom (changeAffine a i))).opensRange =
      PrimeSpectrum.basicOpen (normalize R i (C s)) := by
  let := (changeAffine a i).toAlgebra
  let : IsLocalization.Away (normalize R i (C s)) (Affine A i) :=
    changeAffine_isLocalization s i
  rw [SetLike.ext'_iff]
  exact PrimeSpectrum.localization_away_comap_range (Affine A i) (normalize R i (C s))

/-- Restricting the base change morphism to a standard open gives
the local open immersion into the original projective space. -/
theorem openImmersion_standard_changeBase_away (i : Fin d) :
    IsOpenImmersion ((standard A i).ι ≫ changeBase a d) := by
  let e := Proj.basicOpenIsoSpec (grading A d) (X i) (mem_one A i) one_pos
  have he : e.hom ≫ Proj.awayι (grading A d) (X i) (mem_one A i) one_pos =
      (standard A i).ι := by
    change e.hom ≫ e.inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
  rw [← he, Category.assoc, awayι_changeBase]
  infer_instance

/-- The projective base change by localization is an open immersion. -/
instance changeBase_away_openImmersion (d : ℕ) : IsOpenImmersion (changeBase a d) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsOpenImmersion)
    (standard R) (iSup_standard R (d := d)) fun i => ?_
  have : IsOpenImmersion ((changeBase a d ∣_ standard R i) ≫ (standard R i).ι) := by
    rw [morphismRestrict_ι, changeBase_preimage_standard]
    exact openImmersion_standard_changeBase_away s i
  exact IsOpenImmersion.of_comp _ (standard R i).ι

set_option backward.isDefEq.respectTransparency false in
/-- Inside the original projective space the image of each chart is
the intersection with the inverse image of the principal open. -/
theorem image_standard_changeBase_away (i : Fin d) :
    changeBase a d ''ᵁ standard A i =
      standard R i ⊓ (projection R d ⁻¹ᵁ PrimeSpectrum.basicOpen s) := by
  let u := Proj.awayι (grading R d) (X i) (mem_one R i) one_pos
  let v := Proj.awayι (grading A d) (X i) (mem_one A i) one_pos
  let b := Spec.map (CommRingCat.ofHom (changeAffine a i))
  have h : (v ≫ changeBase a d).opensRange = (b ≫ u).opensRange := by
    rw [SetLike.ext'_iff]
    exact congrArg (fun f : Spec (.of (Affine A i)) ⟶ Space R d => Set.range f) (awayι_changeBase a i)
  rw [Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_comp, Proj.opensRange_awayι] at h
  refine h.trans ?_
  have he : b.opensRange = u ⁻¹ᵁ (projection R d ⁻¹ᵁ PrimeSpectrum.basicOpen s) := by
    rw [← Scheme.Hom.comp_preimage, awayι_projection, SpecMap_preimage_basicOpen]
    exact opensRange_changeAffine_away s i
  rw [he, Scheme.Hom.image_preimage_eq_opensRange_inf, Proj.opensRange_awayι]

/-- Base change to `D(s)` is exactly the open subscheme above `D(s)`. -/
theorem opensRange_changeBase_away (d : ℕ) :
    (changeBase a d).opensRange = projection R d ⁻¹ᵁ PrimeSpectrum.basicOpen s := by
  rw [← Scheme.Hom.image_top_eq_opensRange, ← iSup_standard A (d := d),
    Scheme.Hom.image_iSup]
  simp_rw [image_standard_changeBase_away]
  rw [← iSup_inf_eq, iSup_standard, top_inf_eq]

set_option backward.isDefEq.respectTransparency false in
/-- The structural square for the localization is cartesian. -/
theorem isPullback_changeBase_away (d : ℕ) :
    IsPullback (projection A d) (changeBase a d) (Spec.map (CommRingCat.ofHom a))
      (projection R d) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (changeBase_projection a d)
  rw [opensRange_changeBase_away, Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) s]

end UniformSkoda.ProjectiveScheme
