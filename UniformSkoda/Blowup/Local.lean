module

public import UniformSkoda.Blowup.Embedding

/-!
# Pushing a metric across an open analytic isomorphism

The end of the local blowup succession maps onto a neighbourhood of
the compact set in the global proper space. The metric can be carried
over by the analytic inverse on this open image.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Blowup

open Manifold IsManifold TopologicalSpace Toroidal Reduction UniformSkoda.TestFunction
open scoped Manifold ContDiff

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {G Y : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace Y] [ChartedSpace G Y]
    {H Z : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [TopologicalSpace Z] [ChartedSpace H Z]

variable {K : Background E X} {f : Y → X} {p : Z → Y} {T : Set Y}

theorem inverse_hol [Nonempty Z] (hp : IsLocalDiffeomorph 𝓘(ℂ,H) 𝓘(ℂ,G) ω p)
    (hi : Function.Injective p) (y : Y) (hy : y ∈ range p) :
    ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,H) ω (Function.invFun p) y := by
  obtain ⟨z,rfl⟩ := hy
  have h := hp z
  have ho := h.localInverse_open_source
  refine (h.contMDiffOn_localInverse.contMDiffAt
    (ho.mem_nhds h.localInverse_mem_source)).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds h.localInverse_mem_source] with x hx
  exact hi ((Function.invFun_eq ⟨_,h.localInverse_right_inv hx⟩).trans
    (h.localInverse_right_inv hx).symm)

theorem of_open_model (hp : IsLocalDiffeomorph 𝓘(ℂ,H) 𝓘(ℂ,G) ω p)
    (hi : Function.Injective p) (hr : T ⊆ range p) (hc : IsCompact T)
    (hm : MapsTo f T K.domain) (hl : Liftable H E (f ∘ p)) :
    ∃ L : Background G Y, T ⊆ L.domain ∧ Dominates K L f := by
  by_cases ht : T.Nonempty
  swap
  · exact lift_empty f K ht
  obtain ⟨y,hy⟩ := ht
  obtain ⟨z,_⟩ := hr hy
  let : Nonempty Z := ⟨z⟩
  let k := Function.invFun p
  have he (x : Y) (hx : x ∈ range p) : p (k x) = x := Function.invFun_eq hx
  have hk := inverse_hol hp hi
  have hkc : ContinuousOn k T := fun x hx => (hk x (hr hx)).continuousAt.continuousWithinAt
  have hi' (x : Y) (hx : x ∈ range p) : HasAnalyticLeftInverseAt G H k x :=
    ⟨p,hp.contMDiff _,(hp.isOpen_range.eventually_mem hx).mono fun _ h => he _ h⟩
  have hkm : MapsTo (f ∘ p) (k '' T) K.domain := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Function.comp_apply,he _ (hr hx)]
    exact hm hx
  obtain ⟨P,hP,hP'⟩ := hl K _ (hc.image_of_continuousOn hkc) hkm
  obtain ⟨L,hL,hsub,hL'⟩ := lift_near hp.isOpen_range hk hi' hr
    (mapsTo_iff_image_subset.mpr hP)
  exact ⟨L,hL,congr_map (compose hP' hL') fun x hx => congrArg f (he x (hsub hx))⟩

end UniformSkoda.Blowup
