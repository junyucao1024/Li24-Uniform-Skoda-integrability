module

public import UniformSkoda.Branches.Label
import Mathlib.Tactic

/-!
# Openness of the local power charts after separating branches

A compact ball around a chosen preimage can be taken so small that its
boundary avoids the finite fibre. Its image then cuts out a relatively
open sheet over the punctured locus away from the image of the boundary.
A single test coordinate separates that sheet from all the others.
-/

public section
noncomputable section

open Set Filter Metric Topology
open scoped unitInterval

namespace UniformSkoda.Branches

variable {A : Type*} [TopologicalSpace A] {S : Set A} {C : Set (Cover S)} {c : Cover S}

/-- Any closed condition verified on an open part of the graph persists
on the same open part of its closure. -/
theorem graph_closed_local {K U : Set (A × (Test C → I))}
    (hk : IsClosed K) (hu : IsOpen U) (h : ∀ x ∈ S, graph C x ∈ U → graph C x ∈ K)
    {y : Space C} (hy : y.val ∈ U) : y.val ∈ K := by
  have hs : graph C '' S ∩ U ⊆ K := by
    rintro _ ⟨⟨x, hx, rfl⟩, hu'⟩
    exact h x hx hu'
  exact closure_minimal hs hk (hu.closure_inter ⟨y.property, hy⟩)

theorem graph_closed_near {K : Set (A × (Test C → I))} (hk : IsClosed K)
    {x : Space C} {W : Set A} (hw : IsOpen W) (hx : proj C x ∈ W)
    (h : ∀ y ∈ S, y ∈ W → graph C y ∈ K) : x.val ∈ K :=
  graph_closed_local hk (hw.preimage continuous_fst) h hx

private theorem exists_small_radius {z : Ambient c.p c.q} {V : Set (Ambient c.p c.q)}
    (h : z ∈ ball 0 1) (hv : V ∈ 𝓝 z) :
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ V ∧ c.map z ∉ c.map '' sphere z r := by
  let E := (ball 0 1 ∩ c.map ⁻¹' {c.map z}) \ {z}
  have he : IsClosed E := ((c.finite _).sdiff).isClosed
  have hn : z ∈ Eᶜ := fun h => h.2 rfl
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hv (inter_mem (he.isOpen_compl.mem_nhds hn) (isOpen_ball.mem_nhds h)))
  refine ⟨r, hr, hr'.trans inter_subset_left, ?_⟩
  rintro ⟨w, hw, heq⟩
  have hmem := (hr' (sphere_subset_closedBall hw)).2
  apply hmem.1
  refine ⟨⟨hmem.2, heq⟩, ?_⟩
  rintro rfl
  exact hr.ne (show (0 : ℝ) = r by simpa using (mem_sphere.mp hw))


/-- A closed ball whose boundary misses the given fibre supplies a
relative sheet around that fibre. -/
private theorem openSheet_of_ball {z : Ambient c.p c.q} {r : ℝ}
    (hs : closedBall z r ⊆ ball 0 1) :
    OpenSheet S (c.map '' closedBall z r) (c.map '' sphere z r)ᶜ := by
  rintro x hx hxs ⟨w, hw, rfl⟩
  have hw' : w ∈ ball z r := by
    refine lt_of_le_of_ne (mem_closedBall.mp hw) fun he => ?_
    exact hx (mem_image_of_mem _ (mem_sphere.mpr he))
  exact mem_of_superset (c.opens _ isOpen_ball (ball_subset_closedBall.trans hs) _
    ⟨hxs, mem_image_of_mem _ hw'⟩) (image_mono ball_subset_closedBall)

theorem graph_mem_image [T2Space A] (hc : c ∈ C) {V : Set (Ambient c.p c.q)} (hv : V ⊆ ball 0 1)
    {x : A} (hx : x ∈ S) (h : x ∈ c.map '' V) : graph C x ∈ chartGraph C c '' V := by
  obtain ⟨z, hz, rfl⟩ := h
  have he := proj_lift hc (hv hz)
  exact ⟨z, hz, (val_lift hc (hv hz)).symm.trans
    ((val_eq_graph C _ (he.symm ▸ hx)).trans (congrArg (graph C) he))⟩

theorem mem_image_lift (hc : c ∈ C) {V : Set (Ambient c.p c.q)} (hv : V ⊆ ball 0 1)
    {x : Space C} (h : x.val ∈ chartGraph C c '' V) : x ∈ lift hc '' V := by
  obtain ⟨z, hz, he⟩ := h
  exact ⟨z, hz, Subtype.ext ((val_lift hc (hv hz)).trans he)⟩

/-- Each chart is open on the separated space, even at a partial
intersection of the coordinate divisors. -/
theorem opens_lift [T2Space A] [CompletelyRegularSpace A] (hc : c ∈ C)
    (V : Set (Ambient c.p c.q)) (ho : IsOpen V) (hv : V ⊆ ball 0 1) :
    IsOpen (lift hc '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨r, hr, hr', hn⟩ := exists_small_radius (c := c) (hv hz) (ho.mem_nhds hz)
  have hs := hr'.trans hv
  have hk := ((isCompact_closedBall _ _).image_of_continuousOn (c.continuous.mono hs)).isClosed
  have hw := ((isCompact_sphere z r).image_of_continuousOn
    (c.continuous.mono (sphere_subset_closedBall.trans hs))).isClosed.isOpen_compl
  obtain ⟨f, b, hb, hb0, hbe, hf⟩ := exists_label C hk hw hn (openSheet_of_ball hs)
  have he : (lift hc z).val.2 f = 0 := by
    rw [val_lift hc (hv hz)]
    apply extendFrom_eq (subset_closure_punctured (hv hz))
    rw [← hb0]
    have ht := (hb.continuousAt.comp
      (c.continuous.continuousAt (isOpen_ball.mem_nhds (hv hz)))).tendsto
    refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr)] with w hw'
    exact (hbe (mem_image_of_mem _ hw')).symm
  let U := {x : A × (Test C → I) | x.2 f ≠ 1}
  have hu : IsOpen U := isOpen_ne_fun ((continuous_apply f).comp continuous_snd) continuous_const
  have hm : (lift hc z).val ∈ U := by
    change (lift hc z).val.2 f ≠ 1
    rw [he]
    exact zero_ne_one
  have hclosed := ((isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_chartGraph hc).mono hs)).isClosed
  refine mem_of_superset ((hu.preimage continuous_subtypeVal).mem_nhds hm) ?_
  intro y hy
  refine image_mono hr' (mem_image_lift hc hs (graph_closed_local hclosed hu ?_ hy))
  intro x hx hx'
  apply graph_mem_image hc hs hx
  by_contra h
  exact hx' (hf h)

end UniformSkoda.Branches
