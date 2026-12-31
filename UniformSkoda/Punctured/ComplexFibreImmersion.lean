module

public import UniformSkoda.Punctured.ComplexFibre
public import UniformSkoda.Punctured.ComplexFibreAffine

/-!
# Complex fibres and projective immersions

A preimmersion is an embedding on underlying points and surjective
on stalks. This gives a topological embedding on complex points.
In particular a projective immersion identifies the intrinsic complex
fibre homeomorphically with the projective fibre of the estimate.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter Topology
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured

namespace SchemePoint

variable {Z Y : Scheme.{0}} (e : Z ⟶ Y) [IsPreimmersion e]

/-- A map of complex points into a subscheme is continuous if it is
continuous after composition with the preimmersion. Locally, every
regular function on the subscheme is induced by a section of the
ambient structure sheaf, by surjectivity on stalks. -/
theorem continuous_of_map {B : Type*} [TopologicalSpace B] {f : B → SchemePoint Z}
    (hc : Continuous (map e ∘ f)) : Continuous f := by
  apply continuous_iff.mpr
  intro U b hb
  have hloc (V : Z.Opens) (hv : (f b).base ∈ V) :
      ∀ᶠ y in 𝓝 b, (f y).base ∈ V := by
    obtain ⟨W, ho, he⟩ := e.isEmbedding.isInducing.isOpen_iff.mp V.isOpen
    let W' : Y.Opens := ⟨W, ho⟩
    have hiff (y : B) : (f y).base ∈ V ↔ (map e (f y)).base ∈ W' := by
      change (f y).base ∈ (V : Set Z) ↔ _
      rw [← he]
      rfl
    exact ((continuous_iff.mp hc W' b ((hiff b).mp hv)).1).mono fun y hy => (hiff y).mpr hy
  refine ⟨hloc U hb, fun r => ?_⟩
  obtain ⟨s, hs⟩ := e.stalkMap_surjective (f b).base (Z.presheaf.germ U _ hb r)
  obtain ⟨W, hw, a, ha⟩ := Y.presheaf.exists_germ_eq s
  rw [← ha, Scheme.Hom.germ_stalkMap_apply] at hs
  obtain ⟨V, hv, i, j, hr⟩ :=
    Z.presheaf.germ_eq (f b).base (show (f b).base ∈ e ⁻¹ᵁ W from hw) hb _ _ hs
  refine ((continuous_iff.mp hc W b hw).2 a).congr ?_
  filter_upwards [hloc V hv] with y hy
  change value a (map e (f y)) = value r (f y)
  rw [value_map, ← value_restrict i _ hy, ← value_restrict j _ hy]
  exact congrArg (fun v : Γ(Z, V) => value v (f y)) hr

/-- Preimmersions give topological embeddings on the associated spaces
of complex points. -/
theorem isEmbedding_map : IsEmbedding (map e) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp (continuous_map e)) ?_⟩, ?_⟩
  · apply continuous_id_iff_le.mp
    exact @continuous_of_map Z Y e _ (SchemePoint Z)
      (TopologicalSpace.induced (map e) inferInstance) id continuous_induced_dom
  · intro x y h
    exact SchemePoint.ext ((cancel_mono e).mp (congrArg SchemePoint.hom h))

end SchemePoint

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {d : ℕ}
    (e : Z ⟶ Space ℂ d) [IsPreimmersion e] (he : e ≫ projection ℂ d = complexBase π)

namespace ComplexFibre

theorem isEmbedding_toProjective : IsEmbedding (toProjective (q := q) e he) := by
  refine IsEmbedding.of_comp (continuous_toProjective e he) SchemePoint.continuous_ofProjective ?_
  have h : SchemePoint.ofProjective ∘ toProjective (q := q) e he =
      SchemePoint.map e ∘ Subtype.val :=
    funext fun x => SchemePoint.ext (point_toProjective e he x)
  rw [h]
  exact (SchemePoint.isEmbedding_map e).comp IsEmbedding.subtypeVal

/-- The original fibre and its locus of complex projective lines,
with their respective topologies. -/
@[expose] def projectiveHomeomorph :
    ComplexFibre π q ≃ₜ ↑(projectiveFibre π e q) :=
  (isEmbedding_toProjective e he).toHomeomorph.trans
    (Homeomorph.setCongr (range_toProjective e he))

end ComplexFibre

include he in
/-- For a projective immersion the two connectedness conditions are
equivalent. This includes every immersion provided by a polarization. -/
theorem connectedFibre_iff_projective :
    ConnectedFibre π q ↔ _root_.IsConnected (projectiveFibre π e q) := by
  refine ⟨fun hc => hc.projective e he, fun hc => ?_⟩
  have : ConnectedSpace ↑(projectiveFibre π e q) := isConnected_iff_connectedSpace.mp hc
  let h := (ComplexFibre.projectiveHomeomorph (q := q) e he).symm
  exact h.surjective.connectedSpace h.continuous

end UniformSkoda.Punctured
