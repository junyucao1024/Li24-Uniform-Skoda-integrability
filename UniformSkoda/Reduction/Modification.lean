module

public import UniformSkoda.Reduction.Monomial
public import UniformSkoda.Reduction.Atlas

/-!
# From equations to a proper normal crossings modification

The input is the ideal of an embedded family in a complex manifold.
Smoothness of the punctured family is expressed by its regular locus and
adapted charts of the specified codimension there. No condition on the
singularities over zero is imposed. The proper analytic modification
provided by embedded desingularization and principalization preserves
each nonzero fibre and its connectedness.
-/

public section
noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace UniformSkoda.Reduction

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The intermediate result of saturation, embedded desingularization and
principalization of the base parameter on the smooth strict transform.
`f` takes values in the original support. Holomorphicity and the inverse
germs are evaluated in the ambient manifold. -/
structure Modification (M : AnalyticManifold.{u} ℂ E) (S : Set M) (t : M → ℂ) (d : ℕ) where
  /-- Smooth total space of the modification. -/
  X : AnalyticManifold.{u} ℂ (Fin d → ℂ)
  /-- Blow-down, corestricted to the original family. -/
  f : X → S
  analytic : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, E) ω (Subtype.val ∘ f)
  proper : IsProperMap (Subtype.val ∘ f)
  bijective : BijOn f {x | t (f x) ≠ 0} {y : S | t y ≠ 0}
  inverse : ∀ x, t (f x) ≠ 0 →
    HasAnalyticLeftInverseAt (Fin d → ℂ) E (Subtype.val ∘ f) x
  monomial : ∀ x, t (f x) = 0 → MonomialAt (Fin d → ℂ) d (t ∘ Subtype.val ∘ f) x

variable {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {n c d : ℕ}

/-- The modification is a theorem about the original defining equations.
No extension of the punctured smooth locus as a smooth family is assumed. -/
theorem exists_modification (ψ : E ≃L[ℂ] (Fin n → ℂ))
    (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) (J : AnalyticManifold.IdealSheaf M)
    (hreg : J.support \ {x | t x = 0} ⊆ J.regularLocus)
    (had : HasAdaptedCharts ψ (J.support \ {x | t x = 0}) c) :
    Nonempty (Modification M J.support t (n - c)) := by
  obtain ⟨X, f, hf, hp, hr, hb, hi, hm⟩ := exists_monomial_model ψ ht J hreg had
  have hmap (x : X) : f x ∈ J.support := by
    have hfx : f x ∈ range f := mem_range_self _
    rw [hr] at hfx
    exact closure_minimal sdiff_subset J.isClosed_support hfx
  let F := fun x => (⟨f x, hmap x⟩ : J.support)
  refine ⟨X, F, hf, hp, ⟨fun x hx => hx, ?_, ?_⟩, ?_, hm⟩
  · intro x hx y hy he
    exact hb.injOn hx hy (congrArg Subtype.val he)
  · intro y hy
    obtain ⟨x, hx, he⟩ := hb.surjOn (show y.val ∈ J.support \ {x | t x = 0} from
      ⟨y.property, hy⟩)
    exact ⟨x, hx, Subtype.ext he⟩
  · intro x hx
    obtain ⟨g, hg, h⟩ := hi x hx
    exact ⟨g, hg, (hf.continuous.continuousAt.eventually h).mono fun y hy => hy y rfl⟩

namespace Modification

variable (B : Modification M S t d)

/-- The pulled-back base parameter. -/
@[expose] def π (x : B.X) : ℂ := t (B.f x)

theorem continuous_f : Continuous B.f :=
  IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr B.analytic.continuous

theorem continuous_π (ht : Continuous t) : Continuous B.π := ht.comp B.analytic.continuous

theorem fibre_bij {s : ℂ} (hs : s ≠ 0) :
    BijOn B.f (B.π ⁻¹' {s}) ((fun y : S => t y) ⁻¹' {s}) := by
  have hn (x : B.X) (hx : x ∈ B.π ⁻¹' {s}) : t (B.f x) ≠ 0 :=
    fun h => hs ((show t (B.f x) = s from hx).symm.trans h)
  refine ⟨fun _ hx => hx, fun x hx y hy => B.bijective.injOn (hn x hx) (hn y hy), ?_⟩
  intro y hy
  obtain ⟨x, _, he⟩ := B.bijective.surjOn (show y ∈ {z : S | t z ≠ 0} from
    fun h => hs ((show t y = s from hy).symm.trans h))
  exact ⟨x, (congrArg (fun z : S => t z) he).trans (show t y = s from hy), he⟩

theorem proper_at_zero
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : S => t y) ⁻¹' closedBall 0 ρ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (B.π ⁻¹' closedBall 0 ρ) := by
  obtain ⟨ρ, hρ, hK⟩ := hp
  refine ⟨ρ, hρ, ?_⟩
  have h := B.proper.isCompact_preimage (hK.image continuous_subtypeVal)
  rw [preimage_comp, Subtype.val_injective.preimage_image] at h
  exact h

private theorem preconnected_closed_injection {P Q : Type*} [TopologicalSpace P]
    [TopologicalSpace Q] {F : P → Q} {K : Set P}
    (hF : Continuous F) (hc : IsClosedMap F) (hK : IsClosed K) (hi : InjOn F K)
    (h : IsPreconnected (F '' K)) : IsPreconnected K := by
  have he := IsClosedEmbedding.of_continuous_injective_isClosedMap
    (hF.comp continuous_subtypeVal) (injOn_iff_injective.mp hi) (hc.domRestrict hK)
  have h' : IsPreconnected (K.domRestrict F '' univ) := by
    rwa [image_univ, range_domRestrict]
  have hu := he.isEmbedding.isInducing.isPreconnected_image.mp h'
  exact isPreconnected_iff_preconnectedSpace.mpr ⟨hu⟩

theorem connected (ht : Continuous t)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsPreconnected ((fun y : S => t y) ⁻¹' {s})) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsPreconnected (B.π ⁻¹' {s}) := by
  filter_upwards [self_mem_nhdsWithin, h] with s hs hc
  have hbij := B.fibre_bij hs
  refine preconnected_closed_injection B.analytic.continuous B.proper.isClosedMap
    (isClosed_singleton.preimage (B.continuous_π ht))
    (Subtype.val_injective.injOn.comp hbij.injOn (mapsTo_univ _ _)) ?_
  rw [image_comp, hbij.image_eq]
  exact hc.image _ continuous_subtypeVal.continuousOn

theorem completelyRegular : CompletelyRegularSpace B.X := by
  have : LocallyCompactSpace B.X := ChartedSpace.locallyCompactSpace (Fin d → ℂ) B.X
  infer_instance

end Modification
end UniformSkoda.Reduction
