module

public import UniformSkoda.Branches.Completion
import Mathlib.Tactic

/-!
# A test function separating a local sheet

Let a closed set `K` be relatively open in the punctured locus around
`a`. A cut-off equal to zero at `a` and one away from that neighbourhood
may be set equal to one outside `K`. Its pullback has limits in *all*
charts. Indeed a sufficiently small polydisc, with the coordinate planes
removed, is connected.
-/

public section
noncomputable section

open Set Filter Metric Topology
open scoped unitInterval Classical

namespace UniformSkoda.Branches

variable {A : Type*} [TopologicalSpace A] {S K W : Set A}

/-- Relative openness of a closed sheet on the punctured part of `W`. -/
@[expose] def OpenSheet (S K W : Set A) : Prop :=
  ∀ x ∈ W, x ∈ S → x ∈ K → K ∈ 𝓝[S] x

private theorem sheet_dichotomy (hk : IsClosed K) (ho : OpenSheet S K W)
    {V : Set A} (hv : IsPreconnected V) (hs : V ⊆ S) (hw : V ⊆ W) :
    V ⊆ K ∨ V ⊆ Kᶜ := by
  let U := interior (Sᶜ ∪ K)
  have hu : V ∩ U ⊆ K := by
    intro x hx
    exact Or.resolve_left (interior_subset hx.2) (not_not.mpr (hs hx.1))
  have hc : V ⊆ U ∪ Kᶜ := by
    intro x hx
    by_cases hxk : x ∈ K
    · left
      apply mem_interior_iff_mem_nhds.mpr
      obtain ⟨D, hd, hsub⟩ :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (ho x (hw hx) (hs hx) hxk)
      exact mem_of_superset hd fun y hy => or_iff_not_imp_left.mpr fun h =>
        hsub ⟨hy, not_not.mp h⟩
    · exact Or.inr hxk
  have hd : V ∩ (U ∩ Kᶜ) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => h.2.2 (hu ⟨h.1, h.2.1⟩)
  exact (isPreconnected_iff_subset_of_disjoint.mp hv _ _ isOpen_interior hk.isOpen_compl hc hd).imp
    (fun h _ hx => hu ⟨hx, h hx⟩) id

private def cut (K : Set A) (b : A → I) (x : A) : I := if x ∈ K then b x else 1

omit [TopologicalSpace A] in
private theorem tendsto_cut_one {E : Type*} {l : Filter E} {b : A → I}
    {f : E → A} (hb : Tendsto (b ∘ f) l (𝓝 1)) :
    Tendsto (cut K b ∘ f) l (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hb tendsto_const_nhds ?_ ?_
  · intro x
    simp only [Function.comp_apply, cut]
    split
    · exact le_rfl
    · exact unitInterval.le_one _
  · exact fun _ => unitInterval.le_one _

theorem exists_label [CompletelyRegularSpace A] (C : Set (Cover S)) {a : A}
    (hk : IsClosed K) (hw : IsOpen W) (ha : a ∈ W) (ho : OpenSheet S K W) :
    ∃ f : Test C, ∃ b : A → I, Continuous b ∧ b a = 0 ∧ EqOn f.f b K ∧ EqOn f.f 1 Kᶜ := by
  obtain ⟨b, hb, hb0, hb1⟩ := CompletelyRegularSpace.completely_regular_isOpen a W hw ha
  have hke : EqOn (cut K b) b K := fun _ hx => ite_eq_left hx
  have hnc : EqOn (cut K b) 1 Kᶜ := fun _ hx => ite_eq_right hx
  have hcont : ContinuousOn (cut K b) S := by
    intro x hx
    by_cases hxk : x ∈ K
    · rw [ContinuousWithinAt, hke hxk]
      by_cases hxw : x ∈ W
      · exact (hb.continuousWithinAt).tendsto.congr'
          (show b =ᶠ[𝓝[S] x] cut K b from
            Filter.Eventually.mono (ho x hxw hx hxk) fun _ hy => (hke hy).symm)
      · have hbx : b x = 1 := hb1 hxw
        rw [hbx]
        exact tendsto_cut_one (f := id) (b := b)
          (by simpa only [Function.comp_id, hbx] using (hb.continuousWithinAt (s := S) (x := x)).tendsto)
    · rw [ContinuousWithinAt, hnc hxk]
      exact tendsto_const_nhds.congr' ((eventually_nhdsWithin_of_eventually_nhds
        (hk.isOpen_compl.mem_nhds hxk)).mono fun _ hy => (hnc hy).symm)
  refine ⟨⟨cut K b, hcont, ?_⟩, b, hb, hb0, hke, hnc⟩
  intro d _ z hz
  have hd := d.continuous.continuousAt (isOpen_ball.mem_nhds hz)
  have ht : Tendsto (b ∘ d.map) (𝓝[punctured d.p d.q] z) (𝓝 (b (d.map z))) :=
    ((hb.continuousAt.comp hd).tendsto.mono_left nhdsWithin_le_nhds)
  by_cases hzw : d.map z ∈ W
  · obtain ⟨r, hr, hs, hc⟩ := exists_preconnected_ball hz
      (hd.preimage_mem_nhds (hw.mem_nhds hzw))
    have hc' := hc.image d.map (d.continuous.mono (inter_subset_right.trans punctured_subset))
    have hmem : ∀ᶠ w in 𝓝[punctured d.p d.q] z, w ∈ ball z r ∩ punctured d.p d.q :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)) self_mem_nhdsWithin
    rcases sheet_dichotomy hk ho hc'
      (mapsTo_iff_image_subset.mp (d.puncture.mono_left inter_subset_right))
      (mapsTo_iff_image_subset.mp fun _ h => hs h.1) with h | h
    · exact ⟨_, ht.congr' (hmem.mono fun _ hh => (hke (h (mem_image_of_mem _ hh))).symm)⟩
    · exact ⟨1, tendsto_const_nhds.congr'
        (hmem.mono fun _ hh => (hnc (h (mem_image_of_mem _ hh))).symm)⟩
  · have hbx : b (d.map z) = 1 := hb1 hzw
    rw [hbx] at ht
    exact ⟨1, tendsto_cut_one ht⟩

end UniformSkoda.Branches
