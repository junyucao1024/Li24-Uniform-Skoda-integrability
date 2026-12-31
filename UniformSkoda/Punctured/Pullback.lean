module

public import UniformSkoda.Punctured.Open

/-!
# Restriction of the original family to an open base

Pull the given closed immersion back along an open immersion of
relative projective spaces. The original morphism controls the
relative dimension, and the Cartesian square identifies complex
fibres by their projective coordinates.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra

theorem smooth_cancel_mono {X Y W : Scheme.{0}} {n : ℕ}
    (f : X ⟶ Y) (g : Y ⟶ W) [Mono g] (h : SmoothOfRelativeDimension n (f ≫ g)) :
    SmoothOfRelativeDimension n f := by
  have sq : IsPullback (𝟙 X) f (f ≫ g) g :=
    IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) sq h

variable {R T : Type} [CommRing R] [CommRing T] [Algebra ℂ R] [Algebra ℂ T]
    {p : ComplexPoint R} {d : ℕ} {Z : Scheme.{0}} (f : Z ⟶ (ambient p d).toScheme)
    (k : Space T d ⟶ (ambient p d).toScheme)

/-- Projection of the restricted family to the original total space. -/
abbrev inclusion := pullback.fst f k

/-- The induced projective embedding over the smaller base. -/
abbrev restricted := pullback.snd f k

omit [Algebra ℂ T] in
theorem inclusion_embedding :
    inclusion f k ≫ embedding f = restricted f k ≫ k ≫ (ambient p d).ι := by
  rw [inclusion, embedding, ← Category.assoc, pullback.condition, Category.assoc]

variable [Algebra R T] [IsScalarTower ℂ R T]

/-- The complex points above a new base point are exactly the original
points above its projection. -/
theorem fibre_restricted (q : ComplexPoint T)
    (hk : ∀ P : Point d, point q P ≫ k ≫ (ambient p d).ι = point (q.restrict R) P) :
    ProjectiveScheme.fibre (restricted f k) q = fibre f (q.restrict R) := by
  ext P
  rw [fibre, mem_fibre_iff, mem_fibre_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x ≫ inclusion f k, by
      rw [Category.assoc, inclusion_embedding, ← Category.assoc, hx, hk]⟩
  · rintro ⟨x, hx⟩
    have he : x ≫ f = point q P ≫ k := by
      rw [← cancel_mono (ambient p d).ι, Category.assoc, Category.assoc, hk]
      exact hx
    exact ⟨pullback.lift x (point q P) he, pullback.lift_snd _ _ _⟩

omit [Algebra ℂ T] [IsScalarTower ℂ R T] in
theorem inclusion_toBase
    (hk : k ≫ (ambient p d).ι ≫ projection R d =
      projection T d ≫ Spec.map (CommRingCat.ofHom (algebraMap R T))) :
    inclusion f k ≫ toBase f =
      structureMap (restricted f k) ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
  rw [toBase, structureMap, ← Category.assoc, inclusion_embedding,
    Category.assoc, Category.assoc, hk, structureMap, Category.assoc]

theorem inclusion_toComplex
    (hk : k ≫ (ambient p d).ι ≫ projection R d =
      projection T d ≫ Spec.map (CommRingCat.ofHom (algebraMap R T))) :
    inclusion f k ≫ toComplex f =
      structureMap (restricted f k) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ T)) := by
  rw [toComplex, ← Category.assoc, inclusion_toBase f k hk, Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

omit [Algebra ℂ T] [IsScalarTower ℂ R T] in
theorem smooth_restricted {n : ℕ} [SmoothOfRelativeDimension n (family f)] [IsOpenImmersion k]
    [Mono (Spec.map (CommRingCat.ofHom (algebraMap R T)))]
    (hk : k ≫ (ambient p d).ι ≫ projection R d =
      projection T d ≫ Spec.map (CommRingCat.ofHom (algebraMap R T))) :
    SmoothOfRelativeDimension n (structureMap (restricted f k)) := by
  apply smooth_cancel_mono _ (Spec.map (CommRingCat.ofHom (algebraMap R T)))
  rw [← inclusion_toBase f k hk]
  have : SmoothOfRelativeDimension n (toBase f) := toBase_smooth f
  have h : SmoothOfRelativeDimension (0 + n) (inclusion f k ≫ toBase f) := inferInstance
  rwa [zero_add] at h

end UniformSkoda.Punctured
