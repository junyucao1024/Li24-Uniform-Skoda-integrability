module

public import UniformSkoda.Punctured.ComplexFibre
public import UniformSkoda.Punctured.ComplexFibreAffine
public import UniformSkoda.Proj.GlobalFormSections
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Affine charts for the complex points over the identity

Scalar compatibility is imposed by the structure map to `Spec ℂ`. On an
affine open, evaluation on all its sections recovers the algebra map.
The map into the original space of complex points is continuous in the
topology defined by local regular functions.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set
open UniformSkoda.Reduction UniformSkoda.Punctured UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Connected

attribute [local instance] affineSectionAlgebra

theorem basePoint_prime {A : Type} [CommRing A] [Algebra ℂ A] (p : ComplexPoint A)
    (x : ground) : basePoint p x = p.prime := by
  rw [Subsingleton.elim x (⊥ : PrimeSpectrum ℂ)]
  rfl

variable {Z : Scheme.{0}} (σ : Z ⟶ ground) (U : Z.affineOpens)

/-- `Spec ℂ`-valued points inducing the identity on the ground field. -/
abbrev PointsOver := {x : SchemePoint Z // x.hom ≫ σ = 𝟙 ground}

theorem finiteType_affineSections [LocallyOfFiniteType σ] :
    Algebra.FiniteType ℂ (AffineSections σ U) := by
  change (affineScalars σ U).hom.FiniteType
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
  rw [spec_affineScalars]
  have : IsOpenImmersion U.property.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.property
  exact locallyOfFiniteType_comp U.property.fromSpec σ

/-- View a complex point of the coordinate ring as a point of the scheme. -/
@[expose] def chartPoint (p : ComplexPoint (AffineSections σ U)) : PointsOver σ :=
  ⟨⟨basePoint p ≫ U.property.fromSpec⟩, by
    change (basePoint p ≫ U.property.fromSpec) ≫ σ = _
    rw [Category.assoc, ← spec_affineScalars, basePoint, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext p.commutes)⟩

theorem chartPoint_base (p : ComplexPoint (AffineSections σ U)) :
    (chartPoint σ U p).val.base = U.property.fromSpec p.prime := by
  change (basePoint p ≫ U.property.fromSpec) default = _
  rw [Scheme.Hom.comp_apply, basePoint_prime]

theorem chartPoint_mem (p : ComplexPoint (AffineSections σ U)) :
    (chartPoint σ U p).val.base ∈ U.val := by
  rw [chartPoint_base]
  exact U.property.range_fromSpec.le ⟨_, rfl⟩

theorem value_chartPoint (p : ComplexPoint (AffineSections σ U)) (r : Γ(Z, U.val)) :
    SchemePoint.value r (chartPoint σ U p).val = p r := by
  have hx := chartPoint_mem σ U p
  have he : CommRingCat.ofHom ((chartPoint σ U p).val.evalAt hx) =
      CommRingCat.ofHom p.toRingHom :=
    affine_point_injective U.property ((chartPoint σ U p).val.spec_evalAt hx U.property)
  rw [SchemePoint.value_of_mem hx]
  exact ConcreteCategory.congr_hom he r

theorem continuous_chartPoint : Continuous (chartPoint σ U) := by
  apply Continuous.subtype_mk
  apply SchemePoint.continuous_of_affine
  intro p
  refine ⟨U.val, U.property, chartPoint_mem σ U p, fun r => ?_⟩
  exact (ComplexPoint.continuous_eval (R := AffineSections σ U) r).continuousAt.congr
    (.of_forall fun x => (value_chartPoint σ U x r).symm)

theorem exists_chartPoint (x : PointsOver σ) (hx : x.val.base ∈ U.val) :
    ∃ p : ComplexPoint (AffineSections σ U), chartPoint σ U p = x := by
  have h : affineScalars σ U ≫ CommRingCat.ofHom (x.val.evalAt hx) = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, spec_affineScalars, ← Category.assoc,
      SchemePoint.spec_evalAt x.val hx U.property, x.property, Spec.map_id]
  let p : ComplexPoint (AffineSections σ U) :=
    { __ := x.val.evalAt hx
      commutes' := fun c => ConcreteCategory.congr_hom h c }
  exact ⟨p, Subtype.ext (SchemePoint.ext (x.val.spec_evalAt hx U.property))⟩

end UniformSkoda.Connected
