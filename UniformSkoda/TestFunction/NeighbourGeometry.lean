module

public import UniformSkoda.Snc.RegularRegions

/-!
# A regular chart near a neighbouring component

Li, Lemma 2.1. At a point where two distinct components meet, move in
an SNC chart along the second component and away from all the others.
This gives a regular point where the height is positive and as small
as desired. A smaller fixed chart is then separated from all deeper
intersections, independently of the base parameter.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}

namespace Polydisc

variable (P : S.Polydisc)

/-- The compact image of the entire closed polydisc, including its boundary. -/
@[expose] def closedImage : Set X := P.map '' closedBall 0 1

theorem isCompact_closedImage : IsCompact P.closedImage :=
  (isCompact_closedBall _ _).image_of_continuousOn (P.map.continuousOn.mono P.source)

theorem small_subset_closedImage : P.small ⊆ P.closedImage := by
  apply image_mono
  exact (ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans ball_subset_closedBall

/-- No other component meets even the closed chart image. -/
theorem closedImage_label {j : I} (hj : P.labels = {j}) {x : X}
    (hx : x ∈ P.closedImage) {k : I} (hk : x ∈ S.component k) : k = j := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨l, rfl, _⟩ := (P.branches _ hz k).mp hk
  have hl : P.label l ∈ P.labels := Finset.mem_map.mpr ⟨l, Finset.mem_univ _, rfl⟩
  rwa [hj, Finset.mem_singleton] at hl

theorem central_closedImage_subset {j : I} (hj : P.labels = {j}) :
    S.fibre 0 ∩ P.closedImage ⊆ S.intersection {j} := by
  rintro _ ⟨ht, z, hz, rfl⟩
  change S.π (P.map z) = 0 at ht
  rw [P.equation _ hz] at ht
  obtain ⟨l, _, hl⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left P.a_ne)
  have hm : P.map z ∈ S.component (P.label l) := (P.branches _ hz _).mpr ⟨l, rfl, hl⟩
  have he := P.closedImage_label hj (mem_image_of_mem _ hz) hm
  simp [intersection, ← he, hm]

end Polydisc

variable (S)

/-- The points of a component outside every other component meet each
open set that meets the component. One can move an arbitrarily small
distance by choosing the adapted polydisc inside the given open set. -/
theorem exists_exact_in_open {j : I} {W : Set X} (hW : IsOpen W)
    (hne : (S.component j ∩ W).Nonempty) :
    ∃ x ∈ W, ∀ k, x ∈ S.component k ↔ k = j := by
  classical
  obtain ⟨x, hj, hx⟩ := hne
  obtain ⟨P, he, hm⟩ := S.exists_polydisc (S.vertical j hj) (hW.mem_nhds hx)
  have hlabel : j ∈ P.labels := (P.mem_labels_iff j).mpr (he.symm ▸ hj)
  let z : Ambient P.p P.q := (fun l => if P.label l = j then 0 else 1, 0)
  have hz : z ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    refine ⟨fun l => ?_, by simp [z]⟩
    by_cases h : P.label l = j <;> simp [z, h]
  refine ⟨P.map z, hm hz, fun k => ?_⟩
  rw [P.branches _ hz k]
  constructor
  · rintro ⟨l, rfl, hl⟩
    by_contra h
    simp [z, h] at hl
  · rintro rfl
    obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hlabel
    exact ⟨l, rfl, by simp [z]⟩

/-- A framed one-branch chart centred on the neighbouring component.
Both height bounds hold on the entire compact chart, before slicing by
any fibre or choosing the radii of the tubular regions. -/
theorem exists_neighbour_chart {i j : I} (hij : i ≠ j)
    (hmeet : (S.component i ∩ S.component j).Nonempty)
    {h : X → ℝ} (hc : Continuous h) (hn : ∀ x, 0 ≤ h x)
    (hz : ∀ x, h x = 0 ↔ x ∈ S.component i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : S.Polydisc) (c : ℝ), P.Framed ∧ P.p = 0 ∧ P.labels = {j} ∧ 0 < c ∧
      ∀ x ∈ P.closedImage, c ≤ h x ∧ h x ≤ δ / 2 := by
  obtain ⟨x, hxi, hxj⟩ := hmeet
  have hlow : h x < δ / 2 := ((hz x).mpr hxi).trans_lt (half_pos hδ)
  obtain ⟨y, hy, he⟩ := S.exists_exact_in_open (isOpen_lt hc (continuous_const (y := δ / 2)))
    (show (S.component j ∩ {x | h x < δ / 2}).Nonempty from ⟨x, hxj, hlow⟩)
  change h y < δ / 2 at hy
  have hp : 0 < h y := lt_of_le_of_ne (hn y) fun e => hij ((he i).mp ((hz y).mp e.symm))
  have hy0 := S.vertical j ((he j).mpr rfl)
  obtain ⟨V, hV, hyV⟩ := S.covered y hy0
  obtain ⟨P, hPy, hP⟩ := S.exists_polydisc hy0 (inter_mem (V.isOpen.mem_nhds hyV)
    (hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (half_lt_self hp) hy)))
  have hl : P.labels = {j} := by
    ext k
    rw [P.mem_labels_iff, hPy, he, Finset.mem_singleton]
  have hzero : P.p = 0 := by simpa [Polydisc.labels] using congrArg Finset.card hl
  refine ⟨P, h y / 2, ⟨V, hV, fun _ hw => (hP hw).1⟩, hzero, hl, half_pos hp, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨(hP hw).2.1.le, (hP hw).2.2.le⟩

namespace Polydisc

variable [Fintype I] {S} (P : S.Polydisc)

/-- One small upper bound on all radii keeps the compact chart out of
all deleted tubes. The parameter can then be shrunk for each choice of
positive radii to put the entire slice into the desired open region. -/
theorem eventually_region_of_labels {j : I} (hj : P.labels = {j}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : Finset I → ℝ, (∀ J, 0 < ρ J ∧ ρ J ≤ ε) →
      ∀ᶠ t in 𝓝 (0 : ℂ), S.fibre t ∩ P.closedImage ⊆ S.region ρ {j} := by
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ K ∈ S.deeper {j},
      thickening r (S.intersection K) ⊆ P.closedImageᶜ := by
    refine (eventually_all_finset _).mpr fun K hK => ?_
    obtain ⟨hk, hjk⟩ := S.mem_deeper.mp hK
    have hs : S.intersection K ⊆ P.closedImageᶜ := by
      intro x hx hpx
      exact hjk.2 (fun k h => Finset.mem_singleton.mpr (P.closedImage_label hj hpx (hx k h)))
    obtain ⟨r, hr, hs'⟩ :=
      (S.isCompact_intersection (S.mem_strata.mp hk).1).exists_thickening_subset_open
        P.isCompact_closedImage.isClosed.isOpen_compl hs
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with s hs
    exact (thickening_mono (le_of_lt hs) _).trans hs'
  obtain ⟨ε, hε, hpos⟩ := (he.and self_mem_nhdsWithin).exists
  refine ⟨ε, hpos, ?_⟩
  intro ρ hρ
  have ho := (S.isOpen_region ρ {j}).union P.isCompact_closedImage.isClosed.isOpen_compl
  have hm : S.model.fibre 0 ⊆ S.region ρ {j} ∪ P.closedImageᶜ := by
    intro x hx
    by_cases hp : x ∈ P.closedImage
    · refine Or.inl ⟨self_subset_thickening (hρ _).1 _
        (P.central_closedImage_subset hj ⟨hx, hp⟩), ?_⟩
      intro h
      obtain ⟨K, hk, hK⟩ := mem_iUnion₂.mp h
      exact hε K hk (cthickening_subset_thickening
        (δ₁ := ⟨ρ K / 2, (half_pos (hρ K).1).le⟩)
        ((half_lt_self (hρ K).1).trans_le (hρ K).2) _ hK) hp
    · exact Or.inr hp
  filter_upwards [S.model.eventually_subset_of_central ho hm] with t ht
  exact fun _ hx => (ht hx.1).resolve_right (not_not.mpr hx.2)

end Polydisc
end UniformSkoda.Snc.Family
