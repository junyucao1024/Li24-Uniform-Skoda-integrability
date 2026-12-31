module

public import UniformSkoda.Branches.Polydisc
public import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic

/-!
# Separating branches by continuous functions

Let `S` be the punctured family in a possibly singular base change `A`.
We keep the graph of all interval-valued continuous functions on `S`
that have limits in the given local power charts. Its closure is proper
over `A`, agrees with `S` above `S`, and carries continuous lifts of those
charts. The construction requires no global ordering of the sheets.
-/

public section
noncomputable section

open Set Metric Filter Topology
open scoped unitInterval Classical

namespace UniformSkoda.Branches

variable {A : Type*} [TopologicalSpace A] {S : Set A}

/-- A finite local parametrization of a base change. Over the punctured
family its relatively open images are neighbourhoods. -/
structure Cover (S : Set A) where
  /-- Independent divisorial coordinates. -/
  p : ℕ
  /-- Transverse coordinates. -/
  q : ℕ
  /-- Map from a polydisc to the base change. -/
  map : Ambient p q → A
  continuous : ContinuousOn map (ball 0 1)
  puncture : MapsTo map (punctured p q) S
  finite : ∀ x, (ball 0 1 ∩ map ⁻¹' {x}).Finite
  opens : ∀ V, IsOpen V → V ⊆ ball 0 1 → ∀ x ∈ S ∩ map '' V, map '' V ∈ 𝓝[S] x

variable (C : Set (Cover S))

/-- Bounded continuous functions on `S` extending in each parametrization. -/
structure Test (C : Set (Cover S)) where
  /-- Values outside the punctured locus are irrelevant. -/
  f : A → I
  continuous : ContinuousOn f S
  limit : ∀ c ∈ C, ∀ z ∈ ball (0 : Ambient c.p c.q) 1,
    ∃ b, Tendsto (f ∘ c.map) (𝓝[punctured c.p c.q] z) (𝓝 b)

/-- Graph map on the punctured locus. -/
@[expose] def graph (x : A) : A × (Test C → I) := (x, fun f => f.f x)

/-- The space that separates the local branches. -/
abbrev Space := ↥(closure (graph C '' S))

/-- Forget the test function coordinates. -/
@[expose] def proj (x : Space C) : A := x.val.1

theorem continuous_proj : Continuous (proj C) :=
  continuous_fst.comp continuous_subtypeVal

/-- Projection is proper, by compactness of the product of test intervals. -/
theorem isCompact_preimage {K : Set A} (hK : IsCompact K) :
    IsCompact (proj C ⁻¹' K) := by
  have he : proj C ⁻¹' K = (Subtype.val : Space C → _) ⁻¹' (K ×ˢ univ) := by
    ext
    simp [proj]
  rw [he]
  exact isClosed_closure.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hK.prod isCompact_univ)

theorem continuousOn_graph : ContinuousOn (graph C) S :=
  continuousOn_id.prodMk (continuousOn_pi.mpr fun f => f.continuous)

theorem proj_mem_closure (x : Space C) : proj C x ∈ closure S := by
  have he : MapsTo Prod.fst (graph C '' S) S := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  exact he.closure continuous_fst x.property

/-- Projection has a unique inverse over every point of `S`. -/
theorem val_eq_graph [T2Space A] (x : Space C) (hx : proj C x ∈ S) :
    x.val = graph C (proj C x) := by
  let l := 𝓝[graph C '' S] x.val
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp x.property
  have ht : Tendsto Prod.fst l (𝓝[S] (proj C x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hz
  have h : Tendsto (graph C ∘ Prod.fst) l (𝓝 x.val) := by
    apply tendsto_id.mono_left (show l ≤ 𝓝 x.val from nhdsWithin_le_nhds) |>.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨z, _, rfl⟩ := hy
    rfl
  exact tendsto_nhds_unique h (((continuousOn_graph C) _ hx).tendsto.comp ht)

theorem proj_injOn [T2Space A] : InjOn (proj C) (proj C ⁻¹' S) := by
  intro x hx y hy he
  exact Subtype.ext ((val_eq_graph C x hx).trans ((congrArg _ he).trans (val_eq_graph C y hy).symm))

theorem image_proj_preimage {K : Set A} (hK : K ⊆ S) :
    proj C '' (proj C ⁻¹' K) = K := by
  refine subset_antisymm (image_preimage_subset _ _) ?_
  intro x hx
  exact ⟨⟨graph C x, subset_closure (mem_image_of_mem _ (hK hx))⟩, hx, rfl⟩

theorem isPreconnected_preimage [T2Space A] {K : Set A} (hK : IsPreconnected K) (hs : K ⊆ S) :
    IsPreconnected (proj C ⁻¹' K) := by
  have he : Subtype.val '' (proj C ⁻¹' K) = graph C '' K := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, (val_eq_graph C x (hs hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨_, subset_closure (mem_image_of_mem _ (hs hx))⟩, hx, rfl⟩
  rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image, he]
  exact hK.image _ ((continuousOn_graph C).mono hs)

variable {C} {c : Cover S}

/-- Extend every test coordinate along a local parametrization. -/
@[expose] def chartGraph (C : Set (Cover S)) (c : Cover S) (z : Ambient c.p c.q) :
    A × (Test C → I) :=
  (c.map z, fun f => extendFrom (punctured c.p c.q) (f.f ∘ c.map) z)

theorem continuousOn_chartGraph (hc : c ∈ C) :
    ContinuousOn (chartGraph C c) (ball 0 1) :=
  c.continuous.prodMk (continuousOn_pi.mpr fun f =>
    continuousOn_extendFrom subset_closure_punctured (f.limit c hc))

theorem chartGraph_eq (C : Set (Cover S)) {z : Ambient c.p c.q} (hz : z ∈ punctured c.p c.q) :
    chartGraph C c z = graph C (c.map z) := by
  refine Prod.ext rfl (funext fun f => ?_)
  exact extendFrom_extends (f.continuous.comp
    (c.continuous.mono punctured_subset) c.puncture) z hz

theorem chartGraph_mem (hc : c ∈ C) {z : Ambient c.p c.q} (hz : z ∈ ball 0 1) :
    chartGraph C c z ∈ closure (graph C '' S) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure_punctured hz)
  refine mem_closure_of_tendsto (((continuousOn_chartGraph hc).mono
    (Subset.refl _)) z hz |>.tendsto.mono_left (nhdsWithin_mono _ punctured_subset)) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact ⟨_, c.puncture hw, (chartGraph_eq C hw).symm⟩

/-- The lifted parametrization, with an arbitrary fixed value off the
unit polydisc. -/
@[expose] def lift (hc : c ∈ C) (z : Ambient c.p c.q) : Space C :=
  if hz : z ∈ ball 0 1 then ⟨_, chartGraph_mem hc hz⟩
  else ⟨_, chartGraph_mem hc (mem_ball_self zero_lt_one)⟩

theorem val_lift (hc : c ∈ C) {z : Ambient c.p c.q} (hz : z ∈ ball 0 1) :
    (lift hc z).val = chartGraph C c z := by
  simp only [lift, dite_eq_left hz]

theorem proj_lift (hc : c ∈ C) {z : Ambient c.p c.q} (hz : z ∈ ball 0 1) :
    proj C (lift hc z) = c.map z := congrArg Prod.fst (val_lift hc hz)

theorem continuousOn_lift (hc : c ∈ C) : ContinuousOn (lift hc) (ball 0 1) := by
  rw [IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
  exact (continuousOn_chartGraph hc).congr fun _ hz => val_lift hc hz

end UniformSkoda.Branches
