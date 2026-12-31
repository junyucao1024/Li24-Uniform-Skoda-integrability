module

public import UniformSkoda.TestFunction.LowFactor

/-!
# Locating the inner scale of the test function in Li, Lemma 2.1

On the punctured locus where the height is at most a fixed multiple of
the squared parameter, the continuous factor of `‖π‖²` relative to the
height cannot approach zero. The closure of this locus meets the central
fibre only on the open part of the selected component. Compactness and
properness then give the quantitative inclusion in Li's tubular region.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {i : I} {h : X → ℝ} {A : ℝ}

/-- The low-height part of the punctured family. The condition on
the base parameter matters when taking the closure in the total space. -/
@[expose] def lowLocus (S : Family E X I d) (h : X → ℝ) (A : ℝ) : Set X :=
  {y | S.π y ≠ 0 ∧ h y ≤ A * ‖S.π y‖ ^ 2}

/-- Every central limit of the low-height locus is on precisely the
selected branch. At a further intersection the factor would vanish,
forcing the strict opposite inequality on nearby punctured fibres. -/
theorem DivisorFunction.exact_of_closure_low (hh : S.DivisorFunction i h)
    (hA : 0 < A) {x : X} (hx : x ∈ S.fibre 0) (hl : x ∈ closure (S.lowLocus h A)) :
    ∀ j, x ∈ S.component j ↔ j = i := by
  obtain ⟨R, hc, he, hR⟩ := hh.exists_local_factor hx
  apply hR
  intro hz
  have hlt : R x < 1 / A := hz.trans_lt (one_div_pos.mpr hA)
  obtain ⟨y, hy, heq, hsmall⟩ :=
    ((mem_closure_iff_frequently.mp hl).and_eventually
      (he.and (hc.eventually_lt continuousAt_const hlt))).exists
  have hp : 0 < h y := hh.positive_on_fibre hy.1 rfl
  have hbound : A * R y < 1 := (lt_div_iff₀' hA).mp hsmall
  have hstrict : A * ‖S.π y‖ ^ 2 < h y := by
    rw [heq, ← mul_assoc]
    exact mul_lt_of_lt_one_left hp hbound
  exact hstrict.not_ge hy.2

variable [Fintype I]

/-- If a locus accumulates on only the open stratum of one component,
its nearby slices are in the corresponding region whenever the chosen
tubular radii are sufficiently small and positive. -/
theorem eventually_region_of_exact_limit {L : Set X}
    (he : ∀ x ∈ S.fibre 0, x ∈ closure L → ∀ j, x ∈ S.component j ↔ j = i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : Finset I → ℝ, (∀ J, 0 < ρ J ∧ ρ J ≤ ε) →
      ∀ᶠ t in 𝓝 (0 : ℂ), S.fibre t ∩ closure L ⊆ S.region ρ {i} := by
  have hsep : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ K ∈ S.deeper {i},
      thickening r (S.intersection K) ⊆ (closure L)ᶜ := by
    refine (eventually_all_finset _).mpr fun K hk => ?_
    obtain ⟨hk', hs⟩ := S.mem_deeper.mp hk
    have hn := (S.mem_strata.mp hk').1
    have hsub : S.intersection K ⊆ (closure L)ᶜ := by
      intro x hx hl
      have hj := he x (S.intersection_subset hn hx) hl
      exact hs.2 fun j h => Finset.mem_singleton.mpr ((hj j).mp (hx j h))
    obtain ⟨r, hr, hbound⟩ := (S.isCompact_intersection hn).exists_thickening_subset_open
      isClosed_closure.isOpen_compl hsub
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with s hs
    exact (thickening_mono (le_of_lt hs) _).trans hbound
  obtain ⟨ε, hε, hpos⟩ := (hsep.and self_mem_nhdsWithin).exists
  refine ⟨ε, hpos, ?_⟩
  intro ρ hρ
  have hopen := (S.isOpen_region ρ {i}).union (isClosed_closure (s := L)).isOpen_compl
  have hsub : S.model.fibre 0 ⊆ S.region ρ {i} ∪ (closure L)ᶜ := by
    intro x hx
    by_cases hl : x ∈ closure L
    · have hi : x ∈ S.intersection {i} :=
        fun j hj => (he x hx hl j).mpr (Finset.mem_singleton.mp hj)
      refine Or.inl ⟨self_subset_thickening (hρ _).1 _ hi, ?_⟩
      intro h
      obtain ⟨K, hk, hK⟩ := mem_iUnion₂.mp h
      exact hε K hk (cthickening_subset_thickening
        (δ₁ := ⟨ρ K / 2, (half_pos (hρ K).1).le⟩)
        ((half_lt_self (hρ K).1).trans_le (hρ K).2) _ hK) hl
    · exact Or.inr hl
  filter_upwards [S.model.eventually_subset_of_central hopen hsub] with t ht
  exact fun _ hx => (ht hx.1).resolve_right (not_not.mpr hx.2)

/-- For each fixed inner threshold there is an upper bound on the
radii, chosen before the parameter, ensuring that the entire low locus
belongs to the open region of the selected component. -/
theorem DivisorFunction.eventually_low_region (hh : S.DivisorFunction i h) (hA : 0 < A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : Finset I → ℝ, (∀ J, 0 < ρ J ∧ ρ J ≤ ε) →
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ x ∈ S.fibre t,
        h x ≤ A * ‖t‖ ^ 2 → x ∈ S.region ρ {i} := by
  obtain ⟨ε, hε, hreg⟩ := eventually_region_of_exact_limit
    (fun _ hx => hh.exact_of_closure_low hA hx)
  refine ⟨ε, hε, ?_⟩
  intro ρ hρ
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (hreg ρ hρ)]
    with t ht hr
  intro x hx hlow
  have he : S.π x = t := hx
  refine hr ⟨hx, subset_closure (show x ∈ S.lowLocus h A from ?_)⟩
  change S.π x ≠ 0 ∧ h x ≤ A * ‖S.π x‖ ^ 2
  rw [he]
  exact ⟨ht, hlow⟩

end UniformSkoda.Snc.Family
