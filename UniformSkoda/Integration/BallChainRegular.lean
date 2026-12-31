module

public import UniformSkoda.Snc.Strata
public import UniformSkoda.Strata
import UniformSkoda.WeightedGluing

/-!
# The smooth locus of one connected component

Li §2.3, Lemma 2.3. The paths used in the Harnack argument may run
through the whole smooth part of a component. There is no need for the
part left over after deleting metric tubes to be connected. In an SNC
chart the punctured hyperplane is preconnected and meets every small
neighbourhood of the centre on that branch.
-/

public section
noncomputable section

open Set
open Metric (ball)

namespace UniformSkoda.Snc.Family

/-- A dense part of a connected set stays connected if its intersection
with a suitable open neighbourhood of each point is preconnected. -/
private theorem preconnected_dense_part {X : Type*} [TopologicalSpace X] {C R : Set X}
    (hc : IsPreconnected C)
    (hd : ∀ W : Set X, IsOpen W → (C ∩ W).Nonempty → (C ∩ W ∩ R).Nonempty)
    (hl : ∀ x ∈ C, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W ∩ C ∩ R)) :
    IsPreconnected (C ∩ R) := by
  intro U V hu hv hcov hU hV
  let A := C ∩ R ∩ U
  let B := C ∩ R ∩ V
  have hcl : C ⊆ closure A ∪ closure B := by
    rw [← closure_union]
    intro x hx
    rw [mem_closure_iff]
    intro W hW hxW
    obtain ⟨z, ⟨hzc, hzw⟩, hzr⟩ := hd W hW ⟨x, hx, hxW⟩
    refine ⟨z, hzw, ?_⟩
    rcases hcov ⟨hzc, hzr⟩ with h | h
    · exact Or.inl ⟨⟨hzc, hzr⟩, h⟩
    · exact Or.inr ⟨⟨hzc, hzr⟩, h⟩
  obtain ⟨a, ⟨hac, har⟩, hau⟩ := hU
  obtain ⟨b, ⟨hbc, hbr⟩, hbv⟩ := hV
  obtain ⟨x, hx, hxA, hxB⟩ := isPreconnected_closed_iff.mp hc _ _
    isClosed_closure isClosed_closure hcl
    ⟨a, hac, subset_closure ⟨⟨hac, har⟩, hau⟩⟩ ⟨b, hbc, subset_closure ⟨⟨hbc, hbr⟩, hbv⟩⟩
  obtain ⟨W, hW, hxW, hw⟩ := hl x hx
  obtain ⟨y, hyW, ⟨hyc, hyr⟩, hyu⟩ := mem_closure_iff.mp hxA W hW hxW
  obtain ⟨z, hzW, ⟨hzc, hzr⟩, hzv⟩ := mem_closure_iff.mp hxB W hW hxW
  obtain ⟨w, ⟨⟨_, hwc⟩, hwr⟩, hm⟩ := hw U V hu hv
    (fun _ h => hcov ⟨h.1.2, h.2⟩) ⟨y, ⟨⟨hyW, hyc⟩, hyr⟩, hyu⟩
    ⟨z, ⟨⟨hzW, hzc⟩, hzr⟩, hzv⟩
  exact ⟨w, ⟨hwc, hwr⟩, hm⟩

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d} {i : I}

/-- Removing the other components preserves preconnectedness of a
connected labelled component. This uses only the local SNC charts. -/
theorem isPreconnected_regular_part (hconn : IsPreconnected (S.component i)) :
    IsPreconnected (S.component i ∩ S.model.regular) := by
  let : Nonempty I := ⟨i⟩
  refine preconnected_dense_part hconn (fun _ hW h => S.components.regular_meets hW h) ?_
  intro x hx
  obtain ⟨c, hc, rfl⟩ := S.model.centred x (S.vertical i hx)
  obtain ⟨k, hk⟩ := (S.components.mem_center_iff hc i).mp hx
  refine ⟨c.region, c.isOpen_region, c.centre_mem, ?_⟩
  have he := S.components.patch_eq hc k
  rw [hk] at he
  exact he ▸ c.isPreconnected_patch k

theorem exists_regular_part_chart {x : X} (hx : x ∈ S.component i ∩ S.model.regular) :
    ∃ P : S.Polydisc, P.Framed ∧ P.labels = {i} ∧ x ∈ P.small := by
  obtain ⟨P, hP, rfl⟩ := S.exists_framed (S.vertical i hx.1)
  refine ⟨P, hP, ?_, P.mem_small⟩
  ext j
  rw [P.mem_labels_iff, Finset.mem_singleton]
  exact ⟨fun hj => by_contra fun h => hx.2.2 ⟨j, i, h, hj, hx.1⟩, fun he => he.symm ▸ hx.1⟩

theorem Polydisc.centre_mem_regular_part (P : S.Polydisc) (hl : P.labels = {i}) :
    P.map 0 ∈ S.component i ∩ S.model.regular := by
  have hc (j) : P.map 0 ∈ S.component j ↔ j = i := by
    rw [← P.mem_labels_iff, hl, Finset.mem_singleton]
  refine ⟨(hc i).mpr rfl, P.centre, ?_⟩
  rintro ⟨j, k, hne, hj, hk⟩
  exact hne (((hc j).mp hj).trans ((hc k).mp hk).symm)

theorem Polydisc.p_eq_zero_of_singleton (P : S.Polydisc) (hl : P.labels = {i}) :
    P.p = 0 := by
  simpa [Polydisc.labels] using congrArg Finset.card hl

end UniformSkoda.Snc.Family
