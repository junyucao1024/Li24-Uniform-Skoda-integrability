module

public import UniformSkoda.Connected.Scheme
public import UniformSkoda.Punctured.ComplexFibreImmersion

/-!
# Comparison of scheme and analytic connectedness

The pullback over a punctured base point is a subscheme of the original
family. Its space of complex points over the identity is homeomorphic
to the complex fibre. Zariski density and continuity give the converse
to the connectedness comparison.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology
open UniformSkoda.Reduction UniformSkoda.Punctured UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Connected

variable {Z : Scheme.{0}} (σ : Z ⟶ ground)

/-- Every Zariski open defines an open set in the complex topology. -/
theorem continuous_base : Continuous (fun x : PointsOver σ => x.val.base) := by
  refine continuous_def.mpr fun W ho => ?_
  exact (SchemePoint.isOpen_locus (Z := Z) ⟨W, ho⟩).preimage continuous_subtypeVal

theorem schemePoints_iff [LocallyOfFiniteType σ] :
    ConnectedSpace (PointsOver σ) ↔ ConnectedSpace Z := by
  constructor
  · intro h
    refine (connectedSpace_iff Z).mpr
      ⟨(denseRange_base σ).preconnectedSpace (continuous_base σ), ?_⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty (PointsOver σ))
    exact ⟨x.val.base⟩
  · intro h
    exact schemePoints σ

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    (π : Z ⟶ (curve p).toScheme) (q : ComplexPoint R) (hq : q ≠ p)

theorem immersion_puncturedPoint : IsImmersion (puncturedPoint q hq) := by
  have : IsClosedImmersion (basePoint q) :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom q.toRingHom)
      (fun c => ⟨algebraMap ℂ R c, q.commutes c⟩)
  have : IsImmersion (puncturedPoint q hq ≫ (curve p).ι) := by
    rw [puncturedPoint_ι]
    infer_instance
  exact IsImmersion.of_comp _ (curve p).ι

theorem isEmbedding_toComplexFibre : IsEmbedding (toComplexFibre π q hq) := by
  have := immersion_puncturedPoint q hq
  refine IsEmbedding.of_comp (continuous_toComplexFibre π q hq) continuous_subtypeVal ?_
  exact (SchemePoint.isEmbedding_map (pullback.fst π (puncturedPoint q hq))).comp
    IsEmbedding.subtypeVal

/-- Comparison of the topology defined by regular functions on the
pullback and the topology induced from the original family. -/
@[expose] def pullbackHomeomorph :
    PointsOver (pullback.snd π (puncturedPoint q hq)) ≃ₜ ComplexFibre π q :=
  (isEmbedding_toComplexFibre π q hq).toHomeomorphOfSurjective (surjective_toComplexFibre π q hq)

/-- For a locally finite type family the two connectedness conditions
are equivalent, even at a single base point. -/
theorem connectedFibre_iff_pullback [LocallyOfFiniteType π] :
    ConnectedFibre π q ↔ ConnectedSpace ↥(pullback π (puncturedPoint q hq)) :=
  (pullbackHomeomorph π q hq).connectedSpace_iff.symm.trans (schemePoints_iff _)

end UniformSkoda.Connected
