module

public import UniformSkoda.Proj.PointEquiv
public import UniformSkoda.Embedded.Homogeneous

/-!
# The fibre of a closed immersion as a set of complex lines

Start with morphisms `Spec ℂ ⟶ Z` over the chosen base point. Their
images in projective space are exactly the points satisfying the affine
ideals of the given scheme. The identification is bijective.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.ProjectiveScheme
attribute [local instance] MvPolynomial.gradedAlgebra

variable {T : Type} [CommRing T] [Algebra ℂ T] {d : ℕ} {Z : Scheme.{0}}
    (f : Z ⟶ Space T d) (q : ComplexPoint T)

/-- Projective coordinates of the complex points of the fibre over `q`. -/
@[expose] def fibre : Set (Point d) :=
  {P | ∃ x : ground ⟶ Z, x ≫ structureMap f = basePoint q ∧ x ≫ f = point q P}

theorem mem_fibre_iff (P : Point d) :
    P ∈ fibre f q ↔ ∃ x : ground ⟶ Z, x ≫ f = point q P := by
  refine ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, ?_⟩
  rintro ⟨x, h⟩
  exact ⟨x, by rw [structureMap, ← Category.assoc, h, point_projection], h⟩

/-- The fibre of the scheme and its presentation in the analytic ambient
space have the same complex points, without multiplicities from charts. -/
@[expose] def fibreEquiv [Mono f] :
    fibre f q ≃ {x : ground ⟶ Z // x ≫ structureMap f = basePoint q} := by
  let e (P : fibre f q) := (show ∃ x : ground ⟶ Z,
    x ≫ structureMap f = basePoint q ∧ x ≫ f = point q P.val from P.property)
  refine Equiv.ofBijective (fun P => ⟨(e P).choose, (e P).choose_spec.1⟩) ⟨?_, ?_⟩
  · intro P Q h
    have he : (e P).choose = (e Q).choose := congrArg Subtype.val h
    apply Subtype.ext
    apply point_injective q
    rw [← (e P).choose_spec.2, ← (e Q).choose_spec.2, he]
  · rintro ⟨x, hx⟩
    obtain ⟨P, hP⟩ := point_surjective q (x ≫ f) (by rw [Category.assoc]; exact hx)
    let Q : fibre f q := ⟨P, x, hx, hP.symm⟩
    refine ⟨Q, Subtype.ext ((cancel_mono f).mp ?_)⟩
    exact (e Q).choose_spec.2.trans hP

variable [IsClosedImmersion f]

theorem point_factors_chart {P : Point d} {i : Fin d} (hi : P ∈ patch i) :
    P ∈ fibre f q ↔ ∀ g ∈ ideals f i, q.polynomialPoint (lift i P) g = 0 := by
  rw [mem_fibre_iff, point_fromSpec q hi, point_factors_iff (affine_standard T i) f
    (affine_chart f i)]
  constructor
  · rintro ⟨ψ, hψ⟩ g hg
    have h : ψ.hom (evaluate f i g) = (atSection q hi).hom (sectionMap T i g) :=
      ConcreteCategory.congr_hom hψ _
    rw [atSection_eval, (mem_ideals f i g).mp hg, map_zero] at h
    exact h.symm
  · intro hp
    let θ := Ideal.Quotient.lift (ideals f i) (q.polynomialPoint (lift i P)).toRingHom hp
    let ψ := θ.comp (quotientEquiv f i).symm.toRingHom
    refine ⟨CommRingCat.ofHom ψ, ?_⟩
    ext a
    obtain ⟨g, rfl⟩ := sectionMap_surjective T i a
    change θ ((quotientEquiv f i).symm (evaluate f i g)) =
      (atSection q hi).hom (sectionMap T i g)
    rw [atSection_eval, ← quotientEquiv_mk, RingEquiv.symm_apply_apply]
    rfl

theorem fibre_eq : fibre f q = Embedded.fibre (ideals f) q := by
  ext P
  constructor
  · intro hp i hi
    exact (point_factors_chart f q hi).mp hp
  · intro hp
    obtain ⟨i, hi⟩ := Projective.cover P
    exact (point_factors_chart f q hi).mpr (hp i hi)

/-- The saturated homogeneous ideal of the given embedding. -/
@[expose] def homogeneousIdeal (f : Z ⟶ Space T d) :=
  Embedded.Homogeneous.globalIdeal (ideals f)

theorem fibre_eq_commonZeros :
    fibre f q = Embedded.Homogeneous.commonZeros (homogeneousIdeal f) q := by
  rw [← Embedded.Homogeneous.fibre_patches, homogeneousIdeal,
    Embedded.Homogeneous.patches_globalIdeal _ (compatible f), fibre_eq]

theorem isClosed_fibre : IsClosed (fibre f q) := by
  rw [fibre_eq_commonZeros]
  exact Embedded.Homogeneous.isClosed_commonZeros _ _

theorem isCompact_fibre : IsCompact (fibre f q) := by
  rw [fibre_eq_commonZeros]
  exact Embedded.Homogeneous.isCompact_commonZeros _ _

end UniformSkoda.ProjectiveScheme
