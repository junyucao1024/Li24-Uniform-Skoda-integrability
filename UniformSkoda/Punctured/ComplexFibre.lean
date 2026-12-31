module

public import UniformSkoda.Punctured.ComplexFibreProjective
public import UniformSkoda.Punctured.Graph

/-!
# Intrinsic connectedness of the complex fibres

For Li §1, the fibre of the given family is the space of morphisms out
of `Spec ℂ` over the chosen base point. Equip it with the complex
topology defined by regular functions on the original scheme. For any
map to projective space over ℂ its image is the set of projective lines
used in the analytic estimates. Connectedness passes to this image.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} (π : Z ⟶ (curve p).toScheme) (q : ComplexPoint R)

/-- The complex points lying over the given base point, with their
subspace topology in the space of points of the original scheme. -/
abbrev ComplexFibre :=
  {x : SchemePoint Z // x.hom ≫ affineBase π = basePoint q}

/-- Connectedness of the original complex fibre, before any choice
of embedding, polarization or local parameter. -/
@[expose] def ConnectedFibre : Prop := ConnectedSpace (ComplexFibre π q)

variable {π q} {d : ℕ}

namespace ComplexFibre

variable (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π)

include he in
theorem exists_projective (x : ComplexFibre π q) :
    ∃ P : Point d, point (AlgHom.id ℂ ℂ) P = x.val.hom ≫ e := by
  apply point_surjective
  rw [Category.assoc, he, complexBase, ← Category.assoc, x.property, basePoint, basePoint,
    ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun z => q.commutes z)

/-- The image line of a point of the original complex fibre. -/
@[expose] def toProjective (x : ComplexFibre π q) : Point d :=
  (exists_projective e he x).choose

theorem point_toProjective (x : ComplexFibre π q) :
    point (AlgHom.id ℂ ℂ) (toProjective e he x) = x.val.hom ≫ e :=
  (exists_projective e he x).choose_spec

theorem continuous_toProjective : Continuous (toProjective (q := q) e he) := by
  apply SchemePoint.continuous_of_projective
  have h : (fun x : ComplexFibre π q => SchemePoint.ofProjective (toProjective e he x)) =
      SchemePoint.map e ∘ Subtype.val :=
    funext fun x => SchemePoint.ext (point_toProjective e he x)
  rw [h]
  exact (SchemePoint.continuous_map e).comp continuous_subtypeVal

/-- Identification of the image with the fibre in the projective
coordinates of the estimate. -/
theorem range_toProjective :
    Set.range (toProjective (q := q) e he) = projectiveFibre π e q := by
  ext P
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val.hom, x.property, (point_toProjective e he x).symm⟩
  · rintro ⟨x, hx, hp⟩
    let y : ComplexFibre π q := ⟨⟨x⟩, hx⟩
    exact ⟨y, point_injective (AlgHom.id ℂ ℂ) ((point_toProjective e he y).trans hp)⟩

end ComplexFibre

/-- Li §1. A connected complex fibre has connected image under every
morphism to projective space over the complex ground field. -/
theorem ConnectedFibre.projective (hc : ConnectedFibre π q)
    {d : ℕ} (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π) :
    _root_.IsConnected (projectiveFibre π e q) := by
  have : ConnectedSpace (ComplexFibre π q) := hc
  rw [← ComplexFibre.range_toProjective e he]
  exact isConnected_range (ComplexFibre.continuous_toProjective e he)

end UniformSkoda.Punctured
