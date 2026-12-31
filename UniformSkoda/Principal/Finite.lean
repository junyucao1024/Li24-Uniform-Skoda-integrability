module

public import UniformSkoda.Principal.Adapted
public import Hironaka.Manifold.Chart.Transport
public import Hironaka.Manifold.LocalDiffeomorph

/-!
# Transport and finiteness of the divisorial labels

Over a compact set a finite succession describes the global proper
map. Transport the coordinate identities through that identification.
Only finitely many labelled branches meet the compact central fibre.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Principal

open Manifold IsManifold TopologicalSpace
open scoped Manifold ContDiff

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : AnalyticManifold.{u} ℂ E} {n : ℕ} {π : X → ℂ}
  {J : AnalyticManifold.IdealSheaf X}
  {H : HypersurfaceFamily X} {ψ : E ≃L[ℂ] (Fin n → ℂ)}
  {x : X} {e : OpenPartialHomeomorph X E} {c : {i // x ∈ H.hyp i} → Fin n}
  {I : Type*} {m : I → ℕ} {C : I → Set X}

theorem Adapted.transport {Y : AnalyticManifold.{u} ℂ E} {p : Y → X} {y : Y}
    {B : I → Set Y} (h : Adapted Y n (π ∘ p) B m y)
    (hp : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω p y) (hi : Function.Injective p) :
    Adapted X n π (fun i => p '' B i) m (p y) := by
  obtain ⟨ψ,e,he,hy,s,l,a,hzero,ha,hn,hg⟩ := h
  obtain ⟨g,hyg,hgp⟩ := hp.exists_partialDiffeomorph
  have hm : p y ∈ g.target := by rw [hgp hyg]; exact g.map_source hyg
  have hgy : g.invFun (p y) = y := by rw [hgp hyg]; exact g.left_inv hyg
  have hg' := g.contMDiffOn_invFun.contMDiffAt (g.open_target.mem_nhds hm)
  refine ⟨ψ,transportChart g e,transportChart_mem_maximalAtlas g he,
    ⟨hm,show g.invFun (p y) ∈ e.source by rwa [hgy]⟩,s,l,a ∘ g.invFun,?_,
    ha.comp_of_eq hg' hgy,?_,?_⟩
  · simpa only [transportChart_apply,hgy] using hzero
  · rwa [Function.comp_apply,hgy]
  have ht := hg'.continuousAt.tendsto
  rw [hgy] at ht
  filter_upwards [ht.eventually hg,g.open_target.eventually_mem hm] with z hz hz'
  have heq : p (g.invFun z) = z := (hgp (g.map_target hz')).trans (g.right_inv hz')
  constructor
  · simpa only [Function.comp_apply,transportChart_apply,heq] using hz.1
  intro i
  have hh : z ∈ p '' B i ↔ g.invFun z ∈ B i := by
    conv_lhs => rw [← heq]
    exact hi.mem_set_image
  exact hh.trans (hz.2 i)

@[expose] def used (π : X → ℂ) (C : I → Set X) : Set I :=
  {i | ∃ x, π x = 0 ∧ x ∈ C i}

theorem Adapted.at_centre (h : Adapted X n π C m x) :
    ∃ s : Set X, s ∈ 𝓝 x ∧ {i | (C i ∩ s).Nonempty}.Finite ∧
      ∀ i, x ∈ C i → 0 < m i := by
  obtain ⟨ψ,e,he,hy,s,l,a,hzero,ha,hn,hg⟩ := h
  obtain ⟨W,hw,ho,hxw⟩ := eventually_nhds_iff.mp hg
  refine ⟨W,ho.mem_nhds hxw,(finite_range l).subset ?_,?_⟩
  · rintro i ⟨y,hi,hy'⟩
    obtain ⟨j,hj,_⟩ := ((hw _ hy').2 i).mp hi
    exact ⟨j,hj⟩
  · intro i hi
    obtain ⟨j,rfl,_⟩ := ((hw _ hxw).2 i).mp hi
    exact (hzero j).2

theorem finite_labels (h : ∀ x, π x = 0 → Adapted X n π C m x)
    (hk : IsCompact (π ⁻¹' {0})) : (used π C).Finite := by
  let T := π ⁻¹' {0}
  choose W hw hf _ using fun x : T => (h x.val x.property).at_centre
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun i => interior (W i))
    (fun _ => isOpen_interior) (fun y hy =>
      mem_iUnion.mpr ⟨⟨y,hy⟩,mem_interior_iff_mem_nhds.mpr (hw ⟨y,hy⟩)⟩)
  refine (s.finite_toSet.biUnion (fun i _ => hf i)).subset ?_
  rintro i ⟨x,hx,hxi⟩
  obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_biUnion hj ⟨x,hxi,interior_subset hxj⟩

theorem used_pos (h : ∀ x, π x = 0 → Adapted X n π C m x)
    (i : used π C) : 0 < m i.val := by
  obtain ⟨x,hx,hi⟩ := i.property
  obtain ⟨_,_,_,ht⟩ := (h x hx).at_centre
  exact ht _ hi

theorem Adapted.restrict (h : Adapted X n π C m x) (hx : π x = 0) :
    Adapted X n π (fun i : used π C => C i.val) (fun i => m i.val) x := by
  obtain ⟨ψ,e,he,hy,s,l,a,hzero,ha,hn,hg⟩ := h
  have hu (j : s) : l j ∈ used π C :=
    ⟨x,hx,(hg.self_of_nhds.2 _).mpr ⟨j,rfl,(hzero j).1⟩⟩
  let l' : s ↪ used π C := ⟨fun j => ⟨l j,hu j⟩,fun _ _ hj =>
    l.injective (congrArg Subtype.val hj)⟩
  refine ⟨ψ,e,he,hy,s,l',a,hzero,ha,hn,?_⟩
  filter_upwards [hg] with y hy
  refine ⟨hy.1,fun i => (hy.2 i.val).trans (exists_congr fun j => ?_)⟩
  exact and_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩ Iff.rfl

end UniformSkoda.Principal
