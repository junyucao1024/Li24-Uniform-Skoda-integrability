module

public import UniformSkoda.Integration.InitialCompact
public import UniformSkoda.Snc.Potential
public import UniformSkoda.Snc.Strata

/-!
# The initial regular component in Lemma 2.3

Li §2.3, first paragraph of the proof. A single compact set disjoint
from the crossings holds a near-maximum on every nearby fibre. Choosing
the tubes thin enough keeps this compact set out of every deleted deeper
tube. The parameter can then be shrunk for each choice of positive radii.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] {d : ℕ} (S : Family E X I d)

theorem deeper_singleton_subset_crossings {i : I} {J : Finset I}
    (hJ : J ∈ S.deeper {i}) : S.intersection J ⊆ S.crossings := by
  obtain ⟨_, hi, hne⟩ := S.mem_deeper.mp hJ
  obtain ⟨j, hj, hji⟩ := Finset.not_subset.mp hne
  intro x hx
  exact ⟨j, i, fun e => hji (by simp [e]), hx j hj, hx i (hi (by simp))⟩

/-- For arbitrary positive radii below a fixed upper bound, every nearby
fibre point of a compact set disjoint from crossings is in a regular tube. -/
theorem eventually_compact_regions {K : Set X} (hK : IsCompact K)
    (hd : Disjoint K S.crossings) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : Finset I → ℝ, (∀ J, 0 < ρ J ∧ ρ J ≤ ε) →
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ∩ K ⊆ ⋃ i, S.region ρ {i} := by
  have hε : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : I, ∀ J ∈ S.deeper {i},
      thickening r (S.intersection J) ⊆ Kᶜ := by
    refine eventually_all.mpr fun i => (eventually_all_finset (S.deeper {i})).mpr ?_
    intro J hJ
    have hc := S.isCompact_intersection (S.mem_strata.mp (S.mem_deeper.mp hJ).1).1
    have hs : S.intersection J ⊆ Kᶜ := fun _ hx h =>
      Set.disjoint_left.mp hd h (S.deeper_singleton_subset_crossings hJ hx)
    obtain ⟨δ, hδ, hsub⟩ := hc.exists_thickening_subset_open hK.isClosed.isOpen_compl hs
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with r hr
    exact (thickening_mono (le_of_lt hr) _).trans hsub
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨ε, hεpos, hsep⟩ := (hpos.and hε).exists
  refine ⟨ε, hεpos, ?_⟩
  intro ρ hρ
  let W := ⋃ i, S.region ρ {i}
  have ho : IsOpen (Kᶜ ∪ W) :=
    hK.isClosed.isOpen_compl.union (isOpen_iUnion fun _ => S.isOpen_region ρ _)
  have hcover : S.fibre 0 ⊆ Kᶜ ∪ W := by
    intro x hx
    by_cases hxK : x ∈ K
    · obtain ⟨P, _, he⟩ := S.exists_framed hx
      let i := P.label none
      have hi : x ∈ S.component i := by
        rw [← he, P.branches 0 (mem_closedBall_self zero_le_one)]
        exact ⟨none, rfl, rfl⟩
      have hj : x ∈ S.intersection {i} := by simpa [intersection] using hi
      refine Or.inr (mem_iUnion.mpr ⟨i, self_subset_thickening (hρ _).1 _ hj, ?_⟩)
      intro h
      obtain ⟨J, hJ, hm⟩ := mem_iUnion₂.mp h
      exact hsep i J hJ (cthickening_subset_thickening
        (δ₁ := ⟨ρ J / 2, (half_pos (hρ J).1).le⟩)
        ((half_lt_self (hρ J).1).trans_le (hρ J).2) _ hm) hxK
    · exact Or.inl hxK
  filter_upwards [(S.model.eventually_subset_of_central ho hcover).filter_mono
    nhdsWithin_le_nhds] with t ht
  exact fun _ hx => (ht hx.1).resolve_left (fun h => h hx.2)

/-- The lower bound can be chosen even before the radii. Connectedness of
the nearby fibres is not needed in this step. -/
theorem initial_high_point :
    ∃ ε : ℝ, 0 < ε ∧ ∃ A : ℝ, 0 < A ∧
      ∀ ρ : Finset I → ℝ, (∀ J, 0 < ρ J ∧ ρ J ≤ ε) →
        ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u : X → EReal, S.Normalized t u →
          ∃ i : I, ∃ x ∈ S.fibre t ∩ S.region ρ {i}, ((-A : ℝ) : EReal) ≤ u x := by
  obtain ⟨K, A, hK, hd, hA, hp⟩ := S.model.exists_initial_compact
  obtain ⟨ε, hε, hcov⟩ := S.eventually_compact_regions hK hd
  refine ⟨ε, hε, A, hA, ?_⟩
  intro ρ hρ
  filter_upwards [self_mem_nhdsWithin, hp, hcov ρ hρ] with t ht h high
  intro u hu
  obtain ⟨x, hx, he⟩ := h u (hu.model ht)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (high hx)
  exact ⟨i, x, ⟨hx.1, hi⟩, he⟩

/-- The supremum assertion of Lemma 2.3, before propagation between components. -/
theorem initial_sup :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : Finset I → ℝ, (∀ J, 0 < ρ J ∧ ρ J ≤ ε) →
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u : X → EReal, S.Normalized t u →
        ∃ i : I, ((-A : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) := by
  obtain ⟨ε, hε, A, hA, h⟩ := S.initial_high_point
  refine ⟨ε, hε, fun ρ hρ => ⟨A, hA, ?_⟩⟩
  filter_upwards [h ρ hρ] with t ht
  intro u hu
  obtain ⟨i, x, hx, he⟩ := ht u hu
  exact ⟨i, he.trans (le_sSup (mem_image_of_mem u hx))⟩

end UniformSkoda.Snc.Family
