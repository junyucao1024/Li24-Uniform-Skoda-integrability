module

public import UniformSkoda.Connected.SchemeGlobal
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Connectedness on complex fibres of a punctured family

The pullback to a complex point is a complex scheme in its own right.
Its points over the identity map continuously and surjectively onto the
complex fibre with the topology induced from the original family.
Connectedness of this one pullback is enough. Geometric connectedness
ensures the hypothesis for all punctured base points.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open UniformSkoda.Reduction UniformSkoda.Punctured UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Connected

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} (π : Z ⟶ (curve p).toScheme) (q : ComplexPoint R) (hq : q ≠ p)

theorem prime_injective : Function.Injective (ComplexPoint.prime (R := R)) := by
  intro x y he
  ext a
  have h : a - algebraMap ℂ R (x a) ∈ x.prime.asIdeal := by
    change x (a - algebraMap ℂ R (x a)) = 0
    simp
  rw [he] at h
  change y (a - algebraMap ℂ R (x a)) = 0 at h
  simp [sub_eq_zero] at h
  exact h.symm

include hq in
theorem basePoint_range : range (basePoint q) ⊆ range (curve p).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  rw [basePoint_prime]
  exact fun he => hq (prime_injective he)

/-- The morphism of schemes defined by a complex point away from the
marked point. -/
@[expose] def puncturedPoint : ground ⟶ (curve p).toScheme :=
  IsOpenImmersion.lift (curve p).ι (basePoint q) (basePoint_range q hq)

@[reassoc] theorem puncturedPoint_ι : puncturedPoint q hq ≫ (curve p).ι = basePoint q :=
  IsOpenImmersion.lift_fac _ _ _

theorem mem_complexFibre_iff (x : SchemePoint Z) :
    x.hom ≫ affineBase π = basePoint q ↔ x.hom ≫ π = puncturedPoint q hq := by
  rw [← cancel_mono (curve p).ι, Category.assoc, puncturedPoint_ι]

/-- Forgetting the second projection sends points of the scheme-theoretic
pullback over the identity to the original complex fibre. -/
@[expose] def toComplexFibre
    (x : PointsOver (pullback.snd π (puncturedPoint q hq))) : ComplexFibre π q :=
  ⟨SchemePoint.map (pullback.fst π (puncturedPoint q hq)) x.val, by
    rw [mem_complexFibre_iff π q hq]
    change (x.val.hom ≫ pullback.fst π (puncturedPoint q hq)) ≫ π = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, x.property, Category.id_comp]⟩

theorem continuous_toComplexFibre : Continuous (toComplexFibre π q hq) :=
  ((SchemePoint.continuous_map _).comp continuous_subtypeVal).subtype_mk _

theorem surjective_toComplexFibre : Function.Surjective (toComplexFibre π q hq) := by
  intro x
  have h : x.val.hom ≫ π = 𝟙 ground ≫ puncturedPoint q hq := by
    rw [Category.id_comp]
    exact (mem_complexFibre_iff π q hq x.val).mp x.property
  refine ⟨⟨⟨pullback.lift x.val.hom (𝟙 ground) h⟩, pullback.lift_snd _ _ _⟩, ?_⟩
  exact Subtype.ext (SchemePoint.ext (pullback.lift_fst _ _ _))

include hq in
/-- It suffices that the particular scheme fibre over the chosen
`Spec ℂ` point be connected. -/
theorem connectedFibre_of_pullback [LocallyOfFiniteType π]
    [ConnectedSpace ↥(pullback π (puncturedPoint q hq))] : ConnectedFibre π q := by
  have := schemePoints (pullback.snd π (puncturedPoint q hq))
  exact (surjective_toComplexFibre π q hq).connectedSpace (continuous_toComplexFibre π q hq)

include hq in
/-- Geometrically connected fibres give connected complex fibres
in the topology used for the analytic estimates. -/
theorem connectedFibre [LocallyOfFiniteType π] [GeometricallyConnected π] :
    ConnectedFibre π q := by
  have := GeometricallyConnected.connectedSpace_of_subsingleton
    (pullback.snd π (puncturedPoint q hq))
  exact connectedFibre_of_pullback π q hq

end UniformSkoda.Connected
