module

public import UniformSkoda.Blowup.Agreement

/-!
# A dominating Kähler metric near any compact part of a smooth blowup
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Blowup

open Manifold IsManifold TopologicalSpace Toroidal Reduction UniformSkoda.TestFunction Principal
open scoped Manifold ContDiff

universe u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X Y : AnalyticManifold.{u} ℂ E} {J : AnalyticManifold.IdealSheaf X}
    {π : AnalyticMap Y X} {x : X} {y : Y} {n c : ℕ}
    {ψ : E ≃L[ℂ] (Fin n → ℂ)}

universe v
variable {B : Type v} [Fintype B] {S : B → System J π} {b : B}

theorem exists_patch [FiniteDimensional ℂ E] {K : Background E X}
    (hy : y ∈ (S b).region) (hm : π y ∈ K.domain) :
    ∃ P : Patch E K π, y ∈ P.region ∧ ∃ L : Lift S b y, P.rel = L.rel ∧
      ∀ z ∈ P.region, ∀ᶠ w in 𝓝 z, L.Good w := by
  obtain ⟨V,hV,hv⟩ := hm
  obtain ⟨L⟩ := nonempty_lift hy
  obtain ⟨N,hN⟩ := L.ample hV hv
  obtain ⟨U,hU,ho,hu⟩ := eventually_nhds_iff.mp
    (L.good_near.and ((π.contMDiff.continuous.continuousAt.eventually
      (V.isOpen.eventually_mem hv)).and hN))
  refine ⟨⟨U,ho,V,hV,fun _ h => (hU _ h).2.1,L.rel,?_,?_,?_⟩,hu,L,rfl,?_⟩
  · intro z hz
    have h := (hU z hz).1
    exact ((contDiffAt_fsPotential (n := 2) 1 h.ne).continuousAt.comp
      (L.continuous_vector h)).continuousWithinAt
  · intro z hz G _ _ g u e hg
    subst z
    have h := (hU _ hz).1
    exact (contDiffAt_fsPotential 1 h.ne).comp u (f := L.vector ∘ g)
      (L.smooth_vector h rfl hg)
  · exact fun _ hz => ⟨N,(ho.eventually_mem hz).mono fun w hw => (hU w hw).2.2⟩
  exact fun _ hz => (ho.eventually_mem hz).mono fun w hw => (hU w hw).1

theorem from_cover [FiniteDimensional ℂ E] {T : Set Y}
    (hd : Dense (π ⁻¹' J.supportᶜ)) (K : Background E X)
    (hc : IsCompact T) (hm : MapsTo π T K.domain)
    (hcov : ∀ y ∈ T, ∃ b, y ∈ (S b).region) :
    ∃ L : Background E Y, T ⊆ L.domain ∧ Dominates K L π := by
  choose a ha using fun y : T => hcov y y.property
  choose P hP L hL hgood using fun y : T => exists_patch (ha y) (hm y.property)
  refine assemble P π.contMDiff.continuous π.contMDiff ?_ hc ?_
  · intro i j z hz
    rw [hL,hL]
    exact (L i).agree (L j) hd (hgood _ z hz.1) (hgood _ z hz.2)
  exact fun y hy => ⟨⟨y,hy⟩,hP ⟨y,hy⟩⟩

/-- The only background data needed downstairs are the given Kähler
potentials near the image. The relative terms are constructed from the
actual centre ideal of the monoidal transformation. -/
theorem lift_blowup (hp : π.IsMonoidalTransformation J) : Liftable E E π := by
  intro K T hc hm
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover (fun s : System J π => s.region)
    (fun s => s.isOpen) (fun y _ => mem_iUnion.mpr (system_cover hp y))
  obtain ⟨_,ψ,_,h,_,hb⟩ := hp
  let := FiniteDimensional.of_injective ψ.toLinearMap ψ.injective
  apply from_cover (S := fun a : t => a.val) (hb.dense_preimage_compl h) K hc hm
  intro y hy
  obtain ⟨s,hs,hsy⟩ := mem_iUnion₂.mp (ht hy)
  exact ⟨⟨s,hs⟩,hsy⟩

end UniformSkoda.Blowup
