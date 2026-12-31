module

public import UniformSkoda.Polarization.MorphismChart
public import UniformSkoda.Proj.BaseChangeProjection

/-!
# Projective morphisms from a polarization

The local maps defined by ratios of sections agree on the overlaps
and glue to a morphism over the complex ground field. Its standard
opens and the pullbacks of their coordinate ratios recover the original
data on the scheme, without requiring the nonvanishing loci to be affine.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Polarization.Coordinates

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{0}} {d : ℕ} (A : Coordinates X d) (σ : X ⟶ ground)

/-- The morphism on one nonvanishing locus via the standard affine chart. -/
@[expose] def chartMorphism (i : Fin d) : (A.U i).toScheme ⟶ Space ℂ d :=
  (A.U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (A.affineMap σ i)) ≫
    Proj.awayι (grading ℂ d) (MvPolynomial.X i) (mem_one ℂ i) one_pos

theorem restrict_chartMorphism (i : Fin d) {V : X.Opens} (h : V ≤ A.U i) :
    X.homOfLE h ≫ A.chartMorphism σ i =
      V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ((res h).comp (A.affineMap σ i))) ≫
        Proj.awayι (grading ℂ d) (MvPolynomial.X i) (mem_one ℂ i) one_pos := by
  rw [chartMorphism, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, res,
    CommRingCat.ofHom_hom, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc]

/-- Both restrictions factor through the spectrum of the homogeneous
localization at the product of the two coordinates. -/
theorem chartMorphism_overlap (i j : Fin d) :
    X.homOfLE (show A.U i ⊓ A.U j ≤ A.U i from inf_le_left) ≫ A.chartMorphism σ i =
      X.homOfLE inf_le_right ≫ A.chartMorphism σ j := by
  obtain ⟨h, hl, hr⟩ := A.exists_overlap σ i j
  rw [restrict_chartMorphism, restrict_chartMorphism, ← hl, ← hr,
    CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc, left, right, Proj.SpecMap_awayMap_awayι,
    Proj.SpecMap_awayMap_awayι]

theorem chartMorphism_compatible (i j : Fin d) :
    pullback.fst (A.U i).ι (A.U j).ι ≫ A.chartMorphism σ i =
      pullback.snd (A.U i).ι (A.U j).ι ≫ A.chartMorphism σ j := by
  have h := isPullback_opens_inf (A.U i) (A.U j)
  rw [← cancel_epi h.isoPullback.hom, h.isoPullback_hom_fst_assoc, h.isoPullback_hom_snd_assoc]
  exact A.chartMorphism_overlap σ i j

/-- The absolute projective morphism defined by the given coordinate ratios. -/
@[expose] def morphism : X ⟶ Space ℂ d :=
  (X.openCoverOfIsOpenCover A.U A.cover).glueMorphisms
    (A.chartMorphism σ) (A.chartMorphism_compatible σ)

/-- The restriction of the glued map is the given evaluation on the
standard affine ring, preceded by the canonical map to the spectrum
of sections. -/
@[reassoc] theorem ι_morphism (i : Fin d) :
    (A.U i).ι ≫ A.morphism σ =
      (A.U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (A.affineMap σ i)) ≫
        Proj.awayι (grading ℂ d) (MvPolynomial.X i) (mem_one ℂ i) one_pos :=
  (X.openCoverOfIsOpenCover A.U A.cover).ι_glueMorphisms
    (A.chartMorphism σ) (A.chartMorphism_compatible σ) i

@[reassoc] theorem morphism_projection :
    A.morphism σ ≫ projection ℂ d = σ := by
  refine (X.openCoverOfIsOpenCover A.U A.cover).hom_ext _ _ fun (i : Fin d) => ?_
  change (A.U i).ι ≫ A.morphism σ ≫ projection ℂ d = (A.U i).ι ≫ σ
  have he : CommRingCat.ofHom ((normalize ℂ i).comp C) ≫
      CommRingCat.ofHom (A.affineMap σ i) = CommRingCat.ofHom (scalar σ (A.U i)) :=
    CommRingCat.hom_ext (RingHom.ext (A.affineMap_C σ i))
  rw [ι_morphism_assoc, awayι_projection, ← Spec.map_comp, he, toSpecΓ_scalar]

theorem ι_preimage_standard (i j : Fin d) :
    (A.U i).ι ⁻¹ᵁ (A.morphism σ ⁻¹ᵁ standard ℂ j) = (A.U i).ι ⁻¹ᵁ A.U j := by
  rw [← Scheme.Hom.comp_preimage, ι_morphism, Scheme.Hom.comp_preimage,
    Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen _ _ _ (mem_one ℂ j) one_pos,
    SpecMap_preimage_basicOpen, localizationElem_eq_ratio]
  change (A.U i).toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen (A.affineMap σ i (ratio ℂ i j)) = _
  rw [affineMap_ratio, Scheme.Opens.toSpecΓ_preimage_basicOpen, A.domain,
    Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq]

/-- The nonvanishing locus of the `i`th coordinate is exactly the given open. -/
@[simp] theorem preimage_standard (i : Fin d) :
    A.morphism σ ⁻¹ᵁ standard ℂ i = A.U i := by
  ext x
  have hx : x ∈ ⨆ j, A.U j := by rw [A.cover]; trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact SetLike.ext_iff.mp (A.ι_preimage_standard σ j i) ⟨x, hj⟩

/-- Pullback on the actual section rings recovers the evaluation on
the entire degree-zero localization. -/
@[reassoc] theorem morphism_awayToSection (i : Fin d) :
    Proj.awayToSection (grading ℂ d) (MvPolynomial.X i) ≫
      (A.morphism σ).appLE (standard ℂ i) (A.U i) (A.preimage_standard σ i).ge =
        CommRingCat.ofHom (A.affineMap σ i) := by
  apply toSpecΓ_specMap_injective
  dsimp only
  let e := Proj.basicOpenIsoSpec (grading ℂ d) (MvPolynomial.X i) (mem_one ℂ i) one_pos
  have he : (standard ℂ i).toSpecΓ ≫
      Spec.map (Proj.awayToSection (grading ℂ d) (MvPolynomial.X i)) ≫
      Proj.awayι (grading ℂ d) (MvPolynomial.X i) (mem_one ℂ i) one_pos =
      (standard ℂ i).ι := by
    rw [← Category.assoc]
    change e.hom ≫ e.inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
  rw [← cancel_mono (Proj.awayι (grading ℂ d) (MvPolynomial.X i) (mem_one ℂ i) one_pos),
    Spec.map_comp, Category.assoc, Category.assoc, Category.assoc,
    Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, he, Scheme.Hom.resLE_comp_ι, ι_morphism]

/-- The pullback of the regular function `Xⱼ / Xᵢ` on the standard open. -/
theorem morphism_ratio (i j : Fin d) :
    ((A.morphism σ).appLE (standard ℂ i) (A.U i) (A.preimage_standard σ i).ge).hom
      ((Proj.awayToSection (grading ℂ d) (MvPolynomial.X i)).hom (ratio ℂ i j)) = A.r i j := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, morphism_awayToSection,
    CommRingCat.hom_ofHom, affineMap_ratio]

theorem morphism_sectionMap (i : Fin d) (P : MvPolynomial (Fin d) ℂ) :
    ((A.morphism σ).appLE (standard ℂ i) (A.U i) (A.preimage_standard σ i).ge).hom
      (sectionMap ℂ i P) = A.polynomial σ i P := by
  rw [sectionMap, RingHom.comp_apply, ← RingHom.comp_apply, ← CommRingCat.hom_comp,
    morphism_awayToSection, CommRingCat.hom_ofHom, ← RingHom.comp_apply,
    affineMap_normalize]

theorem morphism_X (i j : Fin d) :
    ((A.morphism σ).appLE (standard ℂ i) (A.U i) (A.preimage_standard σ i).ge).hom
      (sectionMap ℂ i (MvPolynomial.X j)) = A.r i j :=
  (A.morphism_sectionMap σ i _).trans (A.polynomial_X σ i j)

end UniformSkoda.Polarization.Coordinates
