module

public import UniformSkoda.Snc.Atlas
public import UniformSkoda.Coordinates
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Tubular regions of the central intersections

Li §2.1. For every nonempty intersection indexed by a nonempty set
`J`, take an open tubular neighbourhood and delete smaller closed tubes
about all strictly deeper intersections. Two thresholds leave overlap
at the boundaries.
A maximal index set gives the covering, and properness makes it uniform
on a punctured neighbourhood of the base point.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} (S : Family E X I d)

namespace Polydisc

variable {S} (P : S.Polydisc)

/-- A fixed inner domain of a normalized polydisc. -/
@[expose] def small : Set X := P.map '' ball 0 (1 / ↑(2 : ℕ))

/-- The labelled branches meeting the centre. -/
@[expose] def labels : Finset I := Finset.univ.map P.label

/-- A single potential is defined over the entire closed unit polydisc. -/
@[expose] def Framed : Prop :=
  ∃ V ∈ S.frames, MapsTo P.map (closedBall 0 1) V.domain

theorem mem_small : P.map 0 ∈ P.small :=
  mem_image_of_mem _ (mem_ball_self (by norm_num))

theorem isOpen_small : IsOpen P.small :=
  P.map.isOpen_image_of_subset_source isOpen_ball
    ((ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1)).trans (ball_subset_closedBall.trans P.source))

theorem mem_labels_iff (i : I) : i ∈ P.labels ↔ P.map 0 ∈ S.component i := by
  rw [P.branches _ (mem_closedBall_self zero_le_one)]
  simp [labels]

theorem labels_nonempty : P.labels.Nonempty :=
  ⟨P.label none, Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩⟩

theorem label_of_mem_small {x : X} (hx : x ∈ P.small) {i : I} (hi : x ∈ S.component i) :
    i ∈ P.labels := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hz' : z ∈ closedBall 0 1 :=
    ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hz)
  obtain ⟨j, rfl, _⟩ := (P.branches z hz' i).mp hi
  exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩

end Polydisc

theorem exists_framed {x : X} (hx : x ∈ S.fibre 0) :
    ∃ P : S.Polydisc, P.Framed ∧ P.map 0 = x := by
  obtain ⟨V, hV, hxV⟩ := S.covered x hx
  obtain ⟨P, he, hm⟩ := S.exists_polydisc hx (V.isOpen.mem_nhds hxV)
  exact ⟨P, ⟨V, hV, hm⟩, he⟩

/-- The labelled local equations imply closedness of the components. -/
theorem isClosed_component (i : I) : IsClosed (S.component i) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases h : x ∈ S.fibre 0
  · obtain ⟨P, _, rfl⟩ := S.exists_framed h
    apply mem_of_superset (P.isOpen_small.mem_nhds P.mem_small)
    exact fun _ hy hi => hx ((P.mem_labels_iff _).mp (P.label_of_mem_small hy hi))
  · have ho : IsClosed (S.fibre 0) := isClosed_singleton.preimage S.continuous
    exact mem_of_superset (ho.isOpen_compl.mem_nhds h) (compl_subset_compl.mpr (S.vertical i))

/-- The central intersection `E_J`. -/
@[expose] def intersection (J : Finset I) : Set X :=
  {x | ∀ i ∈ J, x ∈ S.component i}

theorem intersection_subset {J : Finset I} (hJ : J.Nonempty) : S.intersection J ⊆ S.fibre 0 := by
  obtain ⟨i, hi⟩ := hJ
  exact fun _ hx => S.vertical i (hx i hi)

theorem isCompact_intersection {J : Finset I} (hJ : J.Nonempty) :
    IsCompact (S.intersection J) := by
  apply S.model.isCompact_central.of_isClosed_subset _ (S.intersection_subset hJ)
  rw [show S.intersection J = ⋂ i ∈ J, S.component i by ext; simp [intersection]]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => S.isClosed_component i

variable [Fintype I]

/-- Nonempty index sets with nonempty intersection. -/
@[expose] def strata : Finset (Finset I) := by
  classical
  exact Finset.univ.filter fun J => J.Nonempty ∧ (S.intersection J).Nonempty

theorem mem_strata {J : Finset I} :
    J ∈ S.strata ↔ J.Nonempty ∧ (S.intersection J).Nonempty := by
  classical
  simp [strata]

theorem Polydisc.labels_mem_strata {S : Family E X I d} (P : S.Polydisc) :
    P.labels ∈ S.strata :=
  S.mem_strata.mpr ⟨P.labels_nonempty, P.map 0, fun i hi => (P.mem_labels_iff i).mp hi⟩

/-- Index sets of strictly deeper nonempty intersections. -/
@[expose] def deeper (J : Finset I) : Finset (Finset I) := by
  classical
  exact S.strata.filter fun K => J ⊂ K

theorem mem_deeper {J K : Finset I} : K ∈ S.deeper J ↔ K ∈ S.strata ∧ J ⊂ K := by
  classical
  simp [deeper]

/-- The open region of `J`, before intersection with a given fibre.
The inner radius is half of the corresponding outer radius. -/
@[expose] def region (ρ : Finset I → ℝ) (J : Finset I) : Set X :=
  thickening (ρ J) (S.intersection J) \
    ⋃ K ∈ S.deeper J, cthickening (ρ K / ↑(2 : ℕ)) (S.intersection K)

theorem isOpen_region (ρ : Finset I → ℝ) (J : Finset I) : IsOpen (S.region ρ J) :=
  isOpen_thickening.sdiff (isClosed_biUnion_finset fun _ _ => isClosed_cthickening)

/-- Among all outer tubes containing a point take one with maximal
index cardinality. It cannot meet the deleted closed tubes at that point. -/
theorem mem_region_maximal {ρ : Finset I → ℝ} (hρ : ∀ J, 0 < ρ J) {x : X}
    (hx : ∃ J ∈ S.strata, x ∈ thickening (ρ J) (S.intersection J)) :
    ∃ J ∈ S.strata, x ∈ S.region ρ J := by
  classical
  let A := S.strata.filter fun J => x ∈ thickening (ρ J) (S.intersection J)
  obtain ⟨J, hJ, hxJ⟩ := hx
  obtain ⟨K, hK, hm⟩ := A.exists_max_image Finset.card ⟨J, Finset.mem_filter.mpr ⟨hJ, hxJ⟩⟩
  obtain ⟨hk, hkx⟩ := Finset.mem_filter.mp hK
  refine ⟨K, hk, hkx, ?_⟩
  intro he
  obtain ⟨L, hl, hxL⟩ := mem_iUnion₂.mp he
  obtain ⟨hl', hkl⟩ := S.mem_deeper.mp hl
  have hi : x ∈ thickening (ρ L) (S.intersection L) :=
    cthickening_subset_thickening (δ₁ := ⟨ρ L / 2, (half_pos (hρ L)).le⟩)
      (half_lt_self (hρ L)) _ hxL
  exact (Finset.card_lt_card hkl).not_ge (hm L (Finset.mem_filter.mpr ⟨hl', hi⟩))

/-- The open regions cover every sufficiently small nonzero fibre. -/
theorem eventually_region_cover {ρ : Finset I → ℝ} (hρ : ∀ J, 0 < ρ J) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ J ∈ S.strata, S.region ρ J := by
  refine (S.model.eventually_subset_of_central
    (isOpen_biUnion fun _ _ => S.isOpen_region _ _) ?_).filter_mono nhdsWithin_le_nhds
  intro x hx
  obtain ⟨P, _, rfl⟩ := S.exists_framed hx
  obtain ⟨J, hJ, h⟩ := S.mem_region_maximal hρ
    ⟨P.labels, P.labels_mem_strata, self_subset_thickening (hρ _) _
      (fun i hi => (P.mem_labels_iff i).mp hi)⟩
  exact mem_iUnion₂.mpr ⟨J, hJ, h⟩

end UniformSkoda.Snc.Family
