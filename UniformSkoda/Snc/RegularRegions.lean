module

public import UniformSkoda.Snc.StrataCover
public import UniformSkoda.Scales

/-!
# High points in the tubular strata

Li §§2.1 and 2.3, the supremum part of (3). Every nonempty central
intersection contains a point on no further component. Small radii
retain such a point in each region. A chart at this point gives a
nonempty slice for all small nonzero parameters. The propagated slice
estimate then gives a uniform lower point, even for the deeper strata.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] {d : ℕ} (S : Family E X I d)

/-- Set just the indicated branch coordinates to zero in a chart through
any point of the intersection. -/
theorem exists_exact_point {J : Finset I} (hJ : J ∈ S.strata) :
    ∃ x : X, ∀ i, x ∈ S.component i ↔ i ∈ J := by
  classical
  obtain ⟨hj, x, hx⟩ := S.mem_strata.mp hJ
  obtain ⟨P, _, rfl⟩ := S.exists_framed (S.intersection_subset hj hx)
  let z : Ambient P.p P.q := (fun j => if P.label j ∈ J then 0 else 1, 0)
  have hz : z ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    refine ⟨fun j => ?_, by simp [z]⟩
    by_cases h : P.label j ∈ J <;> simp [z, h]
  refine ⟨P.map z, fun i => ?_⟩
  rw [P.branches _ hz i]
  constructor
  · rintro ⟨j, rfl, hj⟩
    by_contra h
    simp [z, h] at hj
  · intro hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ((P.mem_labels_iff i).mpr (hx i hi))
    exact ⟨j, rfl, by simp [z, hi]⟩

/-- For every sufficiently small common upper bound on the radii, all
positive choices preserve a central point in every open stratum. -/
theorem eventually_central_regions :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ J ∈ S.strata, ∀ ρ : Finset I → ℝ,
      (∀ K, 0 < ρ K ∧ ρ K ≤ r) → (S.fibre 0 ∩ S.region ρ J).Nonempty := by
  refine (eventually_all_finset S.strata).mpr ?_
  intro J hJ
  obtain ⟨x, hx⟩ := S.exists_exact_point hJ
  have hj : x ∈ S.intersection J := fun i hi => (hx i).mpr hi
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ K ∈ S.deeper J,
      x ∉ thickening r (S.intersection K) := by
    refine (eventually_all_finset (S.deeper J)).mpr fun K hK => ?_
    obtain ⟨hk, hJK⟩ := S.mem_deeper.mp hK
    have hs : S.intersection K ⊆ ({x}ᶜ : Set X) := by
      intro y hy h
      obtain rfl : y = x := h
      exact hJK.2 (fun i hi => (hx i).mp (hy i hi))
    obtain ⟨δ, hδ, hsub⟩ :=
      (S.isCompact_intersection (S.mem_strata.mp hk).1).exists_thickening_subset_open
        isClosed_singleton.isOpen_compl hs
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hδ)] with r hr
    exact fun hm => hsub (thickening_mono (le_of_lt hr) _ hm) rfl
  filter_upwards [he] with r hr
  intro ρ hρ
  refine ⟨x, S.intersection_subset (S.mem_strata.mp hJ).1 hj,
    self_subset_thickening (hρ J).1 _ hj, ?_⟩
  intro h
  obtain ⟨K, hk, hm⟩ := mem_iUnion₂.mp h
  exact hr K hk (cthickening_subset_thickening
    (δ₁ := ⟨ρ K / 2, (half_pos (hρ K).1).le⟩)
    ((half_lt_self (hρ K).1).trans_le (hρ K).2) _ hm)

/-- Choose the adapted radii before the parameter, measure or potential. -/
theorem exists_regular_radii {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Finset I → ℝ, S.AdaptedRadii ρ ∧ (∀ J, ρ J ≤ ε) ∧
      ∀ J ∈ S.strata, (S.fibre 0 ∩ S.region ρ J).Nonempty := by
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, he, hr, hrε⟩ := (S.eventually_central_regions.and
    (hpos.and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hε)))).exists
  obtain ⟨ρ, hρ, hle⟩ := S.exists_adapted_radii (show 0 < r from hr)
  exact ⟨ρ, hρ, fun J => (hle J).trans (le_of_lt hrε),
    fun J hJ => he J hJ ρ fun K => ⟨hρ.1 K, hle K⟩⟩

omit [Fintype I] in
/-- An arbitrary open set meeting the central fibre contains a high point
of every normalized potential on every sufficiently small punctured fibre. -/
theorem eventually_high_in_open {W : Set X} (ho : IsOpen W)
    (hne : (S.fibre 0 ∩ W).Nonempty) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), (S.fibre t ∩ W).Nonempty ∧
      ∀ u, S.Normalized t u → ∃ x ∈ S.fibre t ∩ W, ((-H : ℝ) : EReal) ≤ u x := by
  obtain ⟨x, ht, hx⟩ := hne
  obtain ⟨V, hV, hv⟩ := S.covered x ht
  obtain ⟨P, _, hp⟩ := S.exists_polydisc ht
    (inter_mem (V.isOpen.mem_nhds hv) (ho.mem_nhds hx))
  have hm : MapsTo P.map (closedBall 0 1) V.domain := fun _ hz => (hp hz).1
  let c := P.toChart V hm
  have hc : c ∈ S.model.atlas := P.mem_atlas hV hm
  obtain ⟨H, hH, hs⟩ := S.model.uniform_slice_point hc
  refine ⟨H, hH, ?_⟩
  filter_upwards [self_mem_nhdsWithin, c.eventually_length (c.p + 1), hs] with t ht hT hs
  let r := vertex (p := c.p) (c.length t) none
  have hr : Inside (c.length t) r := vertex_inside hT.1 none
  have hmem (z : LogSpace c.p c.q) (hz : radial z = r) (hw : ‖z.2‖ ≤ 1/4) :
      c.lift t z ∈ S.fibre t ∩ W := by
    have hzt := hr.mem_tube hz hw
    exact ⟨S.model.lift_mem_fibre hc ht hzt,
      (hp (ball_subset_closedBall (logParam_mem_ball (div_ne_zero ht c.a_ne) hzt))).2⟩
  refine ⟨⟨_, hmem (shift c.q r) rfl (by simp [shift])⟩, ?_⟩
  intro u hu
  obtain ⟨z, hz, hw, h⟩ := hs u (hu.model ht) r hr
  exact ⟨_, hmem z hz hw, h⟩

/-- One constant and one punctured neighbourhood work simultaneously
for all open regions, including the regular ones in Li, (3). -/
theorem eventually_high_regions {ρ : Finset I → ℝ}
    (hne : ∀ J ∈ S.strata, (S.fibre 0 ∩ S.region ρ J).Nonempty) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ J ∈ S.strata,
      (S.fibre t ∩ S.region ρ J).Nonempty ∧
        ∀ u, S.Normalized t u →
          ∃ x ∈ S.fibre t ∩ S.region ρ J, ((-H : ℝ) : EReal) ≤ u x := by
  classical
  choose! H hH hh using fun J hJ =>
    S.eventually_high_in_open (S.isOpen_region ρ J) (hne J hJ)
  refine ⟨∑ J ∈ S.strata, H J, Finset.sum_nonneg hH, ?_⟩
  filter_upwards [(eventually_all_finset S.strata).mpr hh] with t ht
  intro J hJ
  refine ⟨(ht J hJ).1, fun u hu => ?_⟩
  obtain ⟨x, hx, hb⟩ := (ht J hJ).2 u hu
  exact ⟨x, hx, (EReal.coe_le_coe_iff.mpr
    (neg_le_neg (Finset.single_le_sum hH hJ))).trans hb⟩

theorem singleton_mem_strata (i : I) : ({i} : Finset I) ∈ S.strata := by
  obtain ⟨x, hx⟩ := S.nonempty i
  exact S.mem_strata.mpr ⟨Finset.singleton_nonempty _, x, by simpa [intersection] using hx⟩

end UniformSkoda.Snc.Family
