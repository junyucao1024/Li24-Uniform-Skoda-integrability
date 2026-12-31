module

public import UniformSkoda.MongeAmpere.GraphRegular
public import UniformSkoda.MongeAmpere.Cartesian

/-!
# Graph charts on the given fibre

The inclusion can be any topological embedding onto the level set.
This lets the very same graph be used on the scheme's complex points
and on the corresponding subset of projective space.
-/

public section
noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff ENNReal
open UniformSkoda.MongeAmpere

namespace UniformSkoda.GraphChart

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {n : ℕ} {s : ℂ}
  (D : GraphChart M S t n s)
  {X : Type w} [TopologicalSpace X] {ι : X → S} {e : OpenPartialHomeomorph X (Space n)}

/-- The inverse chart is given by the fibre graph in the common model
space. No statement about differentials or measures is built in. -/
@[expose] def Represents (ι : X → S) (e : OpenPartialHomeomorph X (Space n)) : Prop :=
  e.target = independent D.dim ⁻¹' D.U ∧
    ∀ z ∈ e.target, ι (e.symm z) = D.f (D.σ (independent D.dim z))

theorem represents_chart [Nonempty X]
    (B : Reduction.Modification M S t (n + 1)) (ht : Continuous t)
    (hi : IsEmbedding ι) (hr : range ι = (fun y : S => t y) ⁻¹' {s}) :
    ∃ e : OpenPartialHomeomorph X (Space n), D.Represents ι e := by
  let L := independent D.dim
  let V := L ⁻¹' D.U
  let F := D.f ∘ D.σ ∘ L
  let a := Function.invFun ι ∘ F
  have ho : IsOpen V := D.isOpen_U.preimage L.continuous
  have he (z) (hz : z ∈ V) : ι (a z) = F z := by
    apply Function.invFun_eq
    change F z ∈ range ι
    rw [hr]
    exact D.base _ hz
  have hinj : InjOn a V := by
    intro x hx y hy h
    apply L.injective
    exact D.injOn_graph hx hy ((he x hx).symm.trans ((congrArg ι h).trans (he y hy)))
  have hn (z) (hz : z ∈ V) : Filter.map a (𝓝 z) = 𝓝 (a z) := by
    apply Filter.map_injective hi.injective
    have heq : ι ∘ a =ᶠ[𝓝 z] F := (ho.eventually_mem hz).mono he
    rw [Filter.map_map, Filter.map_congr heq, hi.map_nhds_eq, he z hz, hr]
    change Filter.map ((D.f ∘ D.σ) ∘ L) (𝓝 z) = _
    rw [← Filter.map_map, show Filter.map L (𝓝 z) = 𝓝 (L z) from L.toHomeomorph.map_nhds_eq z]
    exact B.graph_map_nhds ht D (show L z ∈ D.U from hz)
  have hc : ContinuousOn a V := fun z hz => (show ContinuousAt a z from (hn z hz).le).continuousWithinAt
  have hm : IsOpenMap (V.domRestrict a) := by
    apply IsOpenMap.of_nhds_le
    intro z
    change 𝓝 (a z) ≤ Filter.map (a ∘ (Subtype.val : V → Space n)) (𝓝 z)
    rw [← Filter.map_map, ho.isOpenEmbedding_subtypeVal.map_nhds_eq, hn _ z.property]
  let H := OpenPartialHomeomorph.ofContinuousOpenRestrict hinj.toPartialEquiv hc hm ho
  exact ⟨H.symm, rfl, he⟩

variable {D}

theorem Represents.mem_source (ha : D.Represents ι e) (hi : Function.Injective ι)
    {x : X} (hx : ι x ∈ (D.f ∘ D.σ) '' D.U) : x ∈ e.source := by
  obtain ⟨w, hw, he⟩ := hx
  let z := (independent D.dim).symm w
  have heq : independent D.dim z = w := (independent D.dim).apply_symm_apply _
  have hz : z ∈ e.target := by rw [ha.1, mem_preimage, heq]; exact hw
  have hx' : e.symm z = x := hi ((ha.2 z hz).trans ((congrArg (D.f ∘ D.σ) heq).trans he))
  exact hx' ▸ e.map_target hz

theorem Represents.image (ha : D.Represents ι e) {W : Set X} (hw : W ⊆ e.source) :
    ι '' W = (D.f ∘ D.σ) '' (independent D.dim '' (e '' W)) := by
  rw [← image_comp, ← image_comp]
  apply Set.image_congr
  intro x hx
  exact ((congrArg ι (e.left_inv (hw hx))).symm.trans (ha.2 _ (e.map_source (hw hx))))

end UniformSkoda.GraphChart
