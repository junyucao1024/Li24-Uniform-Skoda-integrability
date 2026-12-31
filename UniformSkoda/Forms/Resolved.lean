module

public import UniformSkoda.Forms.Canonical
public import UniformSkoda.Reduction.Uniformization

/-!
# Pulling the original family back to an adapted chart

Li, §3.1. Over the punctured polydisc the modification followed by the
inclusion of the family in the ambient space has full rank. It is also
injective there. These facts allow us to evaluate the given form in the
coordinates before the finite base change.
-/

public section
noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace UniformSkoda.Reduction.Modification.Uniformization

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {d : ℕ}
  {B : Modification M S t d} (L : B.Uniformization)
  (a : MonomialChart B.π) (ha : a ∈ L.R.atlas)

include ha

/-- Analyticity of the chart in the original ambient space extends across all axes. -/
theorem analyticOn :
    ContMDiffOn 𝓘(ℂ, Ambient a.c.p a.c.q) 𝓘(ℂ, E) ω
      (Subtype.val ∘ B.f ∘ a.c.map) (ball 0 1) :=
  B.analytic.comp_contMDiffOn (L.analytic a ha).2.1

/-- The adapted coordinates are ordinary full-rank parametrizations off the axes. -/
theorem parametrizes : ∀ w ∈ Branches.punctured a.c.p a.c.q,
    ParametrizesAt M (B.f ∘ a.c.map) w ∧ t (B.f (a.c.map w)) ≠ 0 := by
  intro w hw
  have hne : t (B.f (a.c.map w)) ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := (a.central_iff hw.1).mp h
    exact hw.2 i hi
  have h := L.analytic a ha
  exact ⟨⟨(L.analyticOn a ha).contMDiffAt (isOpen_ball.mem_nhds hw.1),
    (B.inverse (a.c.map w) hne).comp (h.2.2 w hw.1)
      (h.2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hw.1))⟩, hne⟩

/-- Injectivity before ramification on the punctured polydisc. -/
theorem injOn :
    InjOn (B.f ∘ a.c.map) (Branches.punctured a.c.p a.c.q) :=
  B.bijective.injOn.comp (a.inj.mono Branches.punctured_subset)
    (fun w hw => (L.parametrizes a ha w hw).2)

end UniformSkoda.Reduction.Modification.Uniformization
