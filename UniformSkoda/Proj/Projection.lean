module

public import UniformSkoda.Proj.Closed
public import UniformSkoda.Proj.Dimension

/-!
# Smooth relative projective families

Over a ring `T` take a closed immersion `Z ⟶ Proj T[X₀,…,X_{d-1}]`.
The induced structure map to `Spec T` restricts on the affine charts to
the spectrum of the algebra map into the normalized quotient.
Consequently scheme-theoretic smoothness of relative dimension `n`
supplies the smoothness and rank conditions in the analytic estimates.
-/

public section
noncomputable section

open MvPolynomial AlgebraicGeometry CategoryTheory

namespace UniformSkoda.ProjectiveScheme
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable (T : Type u) [CommRing T] {d : ℕ}

/-- Constants viewed as sections on a standard open. -/
@[expose] def standardBase (i : Fin d) : CommRingCat.of T ⟶ Γ(Space T d, standard T i) :=
  CommRingCat.ofHom ((normalize T i).comp C) ≫ Proj.awayToSection (grading T d) (X i)

/-- The restriction of the projection to a standard open. -/
theorem standard_projection (i : Fin d) :
    (standard T i).ι ≫ projection T d =
      (standard T i).toSpecΓ ≫ Spec.map (standardBase T i) := by
  let e := Proj.basicOpenIsoSpec (grading T d) (X i) (mem_one T i) one_pos
  have he : e.hom ≫ Proj.awayι (grading T d) (X i) (mem_one T i) one_pos =
      (standard T i).ι := by
    change e.hom ≫ e.inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
  rw [← he, projection, Category.assoc, Proj.awayι_toSpecZero_assoc]
  change ((standard T i).toSpecΓ ≫ Spec.map (Proj.awayToSection (grading T d) (X i))) ≫ _ = _
  rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  ext a
  change _ = sectionMap T i (C a)
  rw [sectionMap, RingHom.comp_apply, normalize_C]
  rfl

variable {T} {Z : Scheme.{u}} (f : Z ⟶ Space T d)

/-- Projection to the coefficient scheme from the given family. -/
abbrev structureMap := f ≫ projection T d

theorem chart_projection (i : Fin d) :
    (chart f i).ι ≫ structureMap f =
      (chart f i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ((evaluate f i).comp C)) := by
  have hm :
      CommRingCat.ofHom ((evaluate f i).comp C) =
        standardBase T i ≫
          f.appLE (standard T i) (chart f i) le_rfl := by
    rw [Scheme.Hom.appLE_eq_app]
    rfl
  rw [hm, Spec.map_comp, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc,
    ← standard_projection, ← Category.assoc (f.resLE _ _ _), Scheme.Hom.resLE_comp_ι]
  exact (Category.assoc _ _ _).symm

variable [IsClosedImmersion f]

/-- The affine chart as an open immersion from the explicit quotient. -/
@[expose] def affineInclusion (i : Fin d) :
    Spec (.of (Embedded.Ring (ideals f) i)) ⟶ Z :=
  Spec.map (quotientEquiv f i).toCommRingCatIso.inv ≫ (affine_chart f i).fromSpec

instance (i : Fin d) : IsOpenImmersion (affineInclusion f i) := by
  unfold affineInclusion
  infer_instance

theorem affine_projection (i : Fin d) :
    affineInclusion f i ≫ structureMap f =
      Spec.map (CommRingCat.ofHom (algebraMap T (Embedded.Ring (ideals f) i))) := by
  have h : (affine_chart f i).fromSpec ≫ structureMap f =
      Spec.map (CommRingCat.ofHom ((evaluate f i).comp C)) := by
    have : IsIso (chart f i).toSpecΓ := by
      rw [← (affine_chart f i).isoSpec_hom]
      infer_instance
    rw [← cancel_epi (chart f i).toSpecΓ, ← Category.assoc, IsAffineOpen.toSpecΓ_fromSpec]
    exact chart_projection f i
  rw [affineInclusion, Category.assoc, h, ← Spec.map_comp]
  congr 1
  ext t
  change (quotientEquiv f i).symm (evaluate f i (C t)) = _
  rw [← quotientEquiv_mk, RingEquiv.symm_apply_apply]
  rfl

/-- Scheme-theoretic smoothness of relative dimension `n` gives
the affine hypotheses without any Jacobian assumptions. -/
theorem smooth_chart {n : ℕ} [SmoothOfRelativeDimension n (structureMap f)] (i : Fin d) :
    Algebra.Smooth T (Embedded.Ring (ideals f) i) ∧
      ∀ p : PrimeSpectrum (Embedded.Ring (ideals f) i),
        Module.rankAtStalk Ω[Embedded.Ring (ideals f) i⁄T] p = n := by
  apply smooth_dimension_of_spec
  rw [← affine_projection]
  have h : SmoothOfRelativeDimension (0 + n) (affineInclusion f i ≫ structureMap f) :=
    inferInstance
  rwa [zero_add] at h

end UniformSkoda.ProjectiveScheme
