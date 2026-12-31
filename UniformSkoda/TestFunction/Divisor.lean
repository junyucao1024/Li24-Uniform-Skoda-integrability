module

public import UniformSkoda.TestFunction.DivisorBump

/-!
# A global squared defining function for each component

Li §2.1, the construction of `h` before Lemma 2.1. Add the local
squared equations with cutoff weights, together with the product
of the complementary cutoffs. The product vanishes near the whole
component and equals one away from the chosen charts. On the component
at least one quotient in the sum is strictly positive. This gives the
smooth local unit needed for the logarithmic derivative computation.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d} {i : I}

namespace DivisorPatch

variable (s : Finset (S.DivisorPatch i))

/-- The global function obtained from a finite collection of marked charts. -/
@[expose] def glue (x : X) : ℝ :=
  (∑ D ∈ s, D.weighted x) + ∏ D ∈ s, (1 - D.cutoff x)

theorem glue_nonneg (x : X) : 0 ≤ glue s x :=
  add_nonneg (Finset.sum_nonneg fun D _ => D.weighted_nonneg _)
    (Finset.prod_nonneg fun D _ => sub_nonneg.mpr (D.cutoff_le_one _))

theorem glue_eq_one {x : X} (hx : ∀ D ∈ s, D.cutoff x = 0) : glue s x = 1 := by
  unfold glue
  rw [Finset.sum_eq_zero (fun D hD => by simp [weighted, hx D hD]),
    Finset.prod_eq_one (fun D hD => by rw [hx D hD, sub_zero]), zero_add]

theorem glue_outside :
    ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, glue s x = 1 := by
  refine ⟨⋃ D ∈ s, D.outer, s.isCompact_biUnion fun D _ => D.outer_compact, ?_⟩
  intro x hx
  exact glue_eq_one s fun D hD => D.cutoff_zero
    (fun hm => hx (mem_iUnion₂.mpr ⟨D, hD, hm⟩))

theorem glue_pos {x : X} (hx : x ∉ S.component i) : 0 < glue s x := by
  by_cases he : ∀ D ∈ s, D.cutoff x = 0
  · rw [glue_eq_one s he]
    exact zero_lt_one
  push Not at he
  obtain ⟨D, hD, hd⟩ := he
  exact add_pos_of_pos_of_nonneg
    (Finset.sum_pos' (fun Q _ => Q.weighted_nonneg x) ⟨D, hD, D.weighted_pos hx hd⟩)
    (Finset.prod_nonneg fun Q _ => sub_nonneg.mpr (Q.cutoff_le_one _))

theorem glue_zero_iff (hc : S.component i ⊆ ⋃ D ∈ s, D.inner) (x : X) :
    glue s x = 0 ↔ x ∈ S.component i := by
  refine ⟨fun h => by_contra fun hx => (glue_pos s hx).ne' h, fun hx => ?_⟩
  obtain ⟨D, hD, hd⟩ := mem_iUnion₂.mp (hc hx)
  unfold glue
  rw [Finset.sum_eq_zero (fun Q _ => Q.weighted_zero hx),
    Finset.prod_eq_zero hD (sub_eq_zero.mpr (D.cutoff_one hd).symm), zero_add]

variable [T2Space X]

theorem continuous_glue : Continuous (glue s) :=
  (continuous_finsetSum _ fun D _ => D.continuous_weighted).add
    (continuous_finsetProd _ fun D _ => continuous_const.sub D.continuous_cutoff)

theorem smooth_glue (P : S.Polydisc) {z : Ambient P.p P.q} (hz : z ∈ ball 0 1) :
    ContDiffAt ℝ ∞ (glue s ∘ P.map) z := by
  exact (ContDiffAt.sum (s := s) (f := fun D => D.weighted ∘ P.map)
    fun D _ => D.smooth_weighted P hz).add
    (contDiffAt_prod (t := s) (f := fun D y => 1 - D.cutoff (P.map y))
      fun D _ => contDiffAt_const.sub (D.smooth_cutoff P hz))

omit [T2Space X] in
/-- Near the selected component at least one inner cutoff is
identically one, so the complementary product vanishes locally. -/
theorem glue_eventually_sum (hc : S.component i ⊆ ⋃ D ∈ s, D.inner)
    {x : X} (hx : x ∈ S.component i) :
    ∀ᶠ y in 𝓝 x, glue s y = ∑ D ∈ s, D.weighted y := by
  obtain ⟨D, hD, hd⟩ := mem_iUnion₂.mp (hc hx)
  filter_upwards [D.inner_open.eventually_mem hd] with y hy
  unfold glue
  rw [Finset.prod_eq_zero hD (sub_eq_zero.mpr (D.cutoff_one hy).symm), add_zero]

/-- Local division at regular points and crossings. The positive
coefficient at a point on the divisor is a sum of nonnegative terms. -/
theorem glue_factor (hc : S.component i ⊆ ⋃ D ∈ s, D.inner)
    (P : S.Polydisc) (k : Option (Fin P.p)) (hk : P.label k = i)
    {z : Ambient P.p P.q} (hz : z ∈ ball 0 1) :
    ∃ a : Ambient P.p P.q → ℝ, ContDiffAt ℝ ∞ a z ∧ 0 < a z ∧
      ∀ᶠ y in 𝓝 z, glue s (P.map y) = ‖y.1 k‖ ^ 2 * a y := by
  by_cases hx : P.map z ∈ S.component i
  · obtain ⟨D, hD, hd⟩ := mem_iUnion₂.mp (hc hx)
    choose a ha hn hp he using fun Q : S.DivisorPatch i => Q.weighted_factor P k hk hz
    refine ⟨fun y => ∑ Q ∈ s, a Q y, ContDiffAt.sum (fun Q _ => ha Q),
      Finset.sum_pos' (fun Q _ => hn Q) ⟨D, hD, hp D (D.cutoff_one hd)⟩, ?_⟩
    filter_upwards [(P.analytic _ (ball_subset_closedBall hz)).continuousAt.eventually
      (glue_eventually_sum s hc hx), (eventually_all_finset s).mpr (fun Q _ => he Q)]
      with y hy hy'
    rw [hy, Finset.mul_sum]
    exact Finset.sum_congr rfl hy'
  have hiff := P.mem_component_iff k (ball_subset_closedBall hz)
  rw [hk] at hiff
  have hne : z.1 k ≠ 0 := hiff.not.mp hx
  let b : Ambient P.p P.q → ℝ := fun y => ‖y.1 k‖ ^ 2
  have hb : ContDiffAt ℝ ∞ b z :=
    (show ContDiffAt ℝ ∞ (fun y : Ambient P.p P.q => y.1 k) z by fun_prop).norm_sq ℂ
  have hb0 : 0 < b z := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  refine ⟨fun y => glue s (P.map y) / b y, (smooth_glue s P hz).div hb hb0.ne',
    div_pos (glue_pos s hx) hb0, ?_⟩
  filter_upwards [hb.continuousAt.eventually_ne hb0.ne'] with y hy
  exact (mul_div_cancel₀ _ hy).symm

theorem isDivisorFunction (hc : S.component i ⊆ ⋃ D ∈ s, D.inner) :
    S.DivisorFunction i (glue s) where
  continuous := continuous_glue s
  nonneg := glue_nonneg s
  zero_iff := glue_zero_iff s hc
  outside := glue_outside s
  smooth := fun P _ hz => (smooth_glue s P hz).contDiffWithinAt
  log_factor := fun P k hk => exists_smooth_log_factor isOpen_ball k (glue s ∘ P.map)
    fun _ hz => glue_factor s hc P k hk hz

end DivisorPatch

/-- Li §2.1, existence of the function associated to any chosen
component. Compactness of the central fibre follows from properness.
No partition of unity on the total space is needed. -/
theorem exists_divisorFunction [T2Space X] (S : Family E X I d) (i : I) :
    ∃ h : X → ℝ, S.DivisorFunction i h := by
  obtain ⟨s, hc⟩ := DivisorPatch.exists_cover S i
  exact ⟨DivisorPatch.glue s, DivisorPatch.isDivisorFunction s hc⟩

end UniformSkoda.Snc.Family
