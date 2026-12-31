module

public import UniformSkoda.TestFunction.DivisorTransition
public import UniformSkoda.Snc.Atlas
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import UniformSkoda.Coordinates

/-!
# Compactly supported local defining functions

Li §2.1. Mark the coordinate belonging to a fixed component on
each adapted polydisc that meets it. Extend the inner cutoff by zero
on the total space. The resulting weighted square is continuous
globally and smooth in any adapted coordinates. We prove its divisibility
by the corresponding squared coordinate on each overlap.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} (S : Family E X I d)

/-- An adapted polydisc with the equation of the chosen component marked. -/
structure DivisorPatch (i : I) where
  P : S.Polydisc
  k : Option (Fin P.p)
  label : P.label k = i

namespace DivisorPatch

variable {S} {i : I} (D : S.DivisorPatch i)

/-- The inner half polydisc on which the cutoff is one. -/
@[expose] def inner : Set X := D.P.map '' ball 0 (1 / 2)

/-- The closed three-quarter polydisc outside which the cutoff is zero. -/
@[expose] def outer : Set X := D.P.map '' closedBall 0 (3 / 4)

/-- A smooth cutoff in the coordinate sup norm. -/
@[expose] def bump : ContDiffBump (0 : Ambient D.P.p D.P.q) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- Extend the local cutoff by zero, even if the partial inverse takes
arbitrary values outside the chart. -/
@[expose] def cutoff : X → ℝ :=
  D.P.map.target.indicator (D.bump ∘ D.P.map.symm)

/-- Squared local equation multiplied by the cutoff. -/
@[expose] def weighted (x : X) : ℝ :=
  D.cutoff x * ‖(D.P.map.symm x).1 D.k‖ ^ 2

theorem inner_open : IsOpen D.inner :=
  D.P.map.isOpen_image_of_subset_source isOpen_ball
    ((ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1)).trans
      (ball_subset_closedBall.trans D.P.source))

theorem outer_compact : IsCompact D.outer :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (D.P.map.continuousOn.mono ((closedBall_subset_closedBall
      (by norm_num : (3:ℝ)/4 ≤ 1)).trans D.P.source))

theorem outer_subset : D.outer ⊆ D.P.map '' ball 0 1 :=
  image_mono (closedBall_subset_ball (by norm_num))

theorem outer_target : D.outer ⊆ D.P.map.target := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := D.outer_subset hx
  exact D.P.map.map_source (D.P.source (ball_subset_closedBall hz))

theorem cutoff_on_target {x : X} (hx : x ∈ D.P.map.target) :
    D.cutoff x = D.bump (D.P.map.symm x) := indicator_of_mem hx _

theorem cutoff_one {x : X} (hx : x ∈ D.inner) : D.cutoff x = 1 := by
  obtain ⟨z, hz, rfl⟩ := hx
  have h := D.P.source (ball_subset_closedBall
    (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hz))
  rw [D.cutoff_on_target (D.P.map.map_source h), D.P.map.left_inv h]
  exact D.bump.one_of_mem_closedBall (ball_subset_closedBall hz)

theorem cutoff_zero {x : X} (hx : x ∉ D.outer) : D.cutoff x = 0 := by
  by_cases hm : x ∈ D.P.map.target
  · rw [D.cutoff_on_target hm]
    apply D.bump.zero_of_le_dist
    by_contra! h
    exact hx ⟨_, mem_closedBall.mpr h.le, D.P.map.right_inv hm⟩
  exact indicator_of_notMem hm _

theorem cutoff_nonneg (x : X) : 0 ≤ D.cutoff x :=
  indicator_nonneg (fun _ _ => D.bump.nonneg) _

theorem cutoff_le_one (x : X) : D.cutoff x ≤ 1 := by
  by_cases hx : x ∈ D.P.map.target
  · rw [D.cutoff_on_target hx]
    exact D.bump.le_one
  rw [cutoff, indicator_of_notMem hx]
  exact zero_le_one

theorem weighted_nonneg (x : X) : 0 ≤ D.weighted x :=
  mul_nonneg (D.cutoff_nonneg _) (sq_nonneg _)

theorem weighted_zero {x : X} (hx : x ∈ S.component i) : D.weighted x = 0 := by
  by_cases hm : x ∈ D.outer
  · obtain ⟨z, hz, rfl⟩ := D.outer_subset hm
    have hz' := ball_subset_closedBall hz
    have hm := D.P.mem_component_iff D.k hz'
    rw [D.label] at hm
    have he := hm.mp hx
    simp [weighted, D.P.map.left_inv (D.P.source hz'), he]
  simp [weighted, D.cutoff_zero hm]

theorem weighted_pos {x : X} (hx : x ∉ S.component i) (hc : D.cutoff x ≠ 0) :
    0 < D.weighted x := by
  have hm : x ∈ D.outer := by_contra fun h => hc (D.cutoff_zero h)
  obtain ⟨z, hz, rfl⟩ := D.outer_subset hm
  have hz' := ball_subset_closedBall hz
  have hm := D.P.mem_component_iff D.k hz'
  rw [D.label] at hm
  have he := hm.not.mp hx
  rw [weighted, D.P.map.left_inv (D.P.source hz')]
  exact mul_pos ((D.cutoff_nonneg _).lt_of_ne' hc) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr he))

variable [T2Space X]

theorem cutoff_eventually_zero {x : X} (hx : x ∉ D.outer) :
    D.cutoff =ᶠ[𝓝 x] fun _ => 0 :=
  (D.outer_compact.isClosed.isOpen_compl.eventually_mem hx).mono fun _ hy => D.cutoff_zero hy

theorem weighted_eventually_zero {x : X} (hx : x ∉ D.outer) :
    D.weighted =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [D.cutoff_eventually_zero hx] with y hy
  simp [weighted, hy]

theorem continuous_cutoff : Continuous D.cutoff := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ D.outer
  · have ht := D.outer_target hx
    apply (D.bump.continuous.continuousAt.comp (D.P.map.continuousAt_symm ht)).congr_of_eventuallyEq
    exact (D.P.map.open_target.eventually_mem ht).mono fun _ hy => D.cutoff_on_target hy
  exact continuousAt_const.congr_of_eventuallyEq (D.cutoff_eventually_zero hx)

theorem continuous_weighted : Continuous D.weighted := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ D.outer
  · have hc := D.P.map.continuousAt_symm (D.outer_target hx)
    exact D.continuous_cutoff.continuousAt.mul
      (((continuous_apply D.k).continuousAt.comp hc.fst).norm.pow 2)
  exact continuousAt_const.congr_of_eventuallyEq (D.weighted_eventually_zero hx)

theorem smooth_cutoff (Q : S.Polydisc) {z : Ambient Q.p Q.q} (hz : z ∈ ball 0 1) :
    ContDiffAt ℝ ∞ (D.cutoff ∘ Q.map) z := by
  have hc := (Q.analytic z (ball_subset_closedBall hz)).continuousAt
  by_cases hx : Q.map z ∈ D.outer
  · obtain ⟨w, hw, hwz⟩ := D.outer_subset hx
    have ha := Polydisc.analyticAt_transition hz hw hwz.symm
    have ht := D.outer_target hx
    apply (D.bump.contDiffAt.comp z (ha.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
    filter_upwards [hc.eventually (D.P.map.open_target.eventually_mem ht)] with y hy
    exact D.cutoff_on_target hy
  exact contDiffAt_const.congr_of_eventuallyEq ((D.cutoff_eventually_zero hx).comp_tendsto
    hc.tendsto)

theorem smooth_weighted (Q : S.Polydisc) {z : Ambient Q.p Q.q} (hz : z ∈ ball 0 1) :
    ContDiffAt ℝ ∞ (D.weighted ∘ Q.map) z := by
  by_cases hx : Q.map z ∈ D.outer
  · obtain ⟨w, hw, hwz⟩ := D.outer_subset hx
    have ha := Polydisc.analyticAt_transition hz hw hwz.symm
    have hb : ContDiffAt ℝ ∞ (D.P.map.symm ∘ Q.map) z := ha.contDiffAt.restrict_scalars ℝ
    have hd : ContDiffAt ℝ ∞ (fun y => (D.P.map.symm (Q.map y)).1 D.k) z := by
      exact (contDiffAt_pi.mp hb.fst) D.k
    exact (D.smooth_cutoff Q hz).mul (hd.norm_sq ℂ)
  exact contDiffAt_const.congr_of_eventuallyEq ((D.weighted_eventually_zero hx).comp_tendsto
    (Q.analytic z (ball_subset_closedBall hz)).continuousAt.tendsto)

/-- The quotient of each summand is nonnegative. It is strictly
positive wherever that summand has cutoff one. -/
theorem weighted_factor (Q : S.Polydisc) (l : Option (Fin Q.p)) (hl : Q.label l = i)
    {z : Ambient Q.p Q.q} (hz : z ∈ ball 0 1) :
    ∃ a : Ambient Q.p Q.q → ℝ, ContDiffAt ℝ ∞ a z ∧ 0 ≤ a z ∧
      (D.cutoff (Q.map z) = 1 → 0 < a z) ∧
      ∀ᶠ y in 𝓝 z, D.weighted (Q.map y) = ‖y.1 l‖ ^ 2 * a y := by
  by_cases hx : Q.map z ∈ D.outer
  · obtain ⟨w, hw, hwz⟩ := D.outer_subset hx
    obtain ⟨u, hu, h0, he⟩ :=
      Polydisc.transition_unit hz hw hwz.symm (hl.trans D.label.symm)
    have hU : ContDiffAt ℝ ∞ u z := hu.contDiffAt.restrict_scalars ℝ
    refine ⟨fun y => D.cutoff (Q.map y) * ‖u y‖ ^ 2,
      (D.smooth_cutoff Q hz).mul (hU.norm_sq ℂ),
      mul_nonneg (D.cutoff_nonneg _) (sq_nonneg _), ?_, ?_⟩
    · intro hc
      simp only [hc, one_mul]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h0)
    filter_upwards [he] with y hy
    rw [weighted, hy, norm_mul, mul_pow]
    ring
  refine ⟨fun _ => 0, contDiffAt_const, le_rfl, ?_, ?_⟩
  · simp [D.cutoff_zero hx]
  filter_upwards [(Q.analytic z (ball_subset_closedBall hz)).continuousAt.eventually
    (D.weighted_eventually_zero hx)] with y hy
  simpa only [mul_zero] using hy

/-- Compactness of the central fibre supplies finitely many inner
polydiscs covering this component. No distance on the total space is
required. -/
theorem exists_cover (S : Family E X I d) (i : I) :
    ∃ s : Finset (S.DivisorPatch i), S.component i ⊆ ⋃ D ∈ s, D.inner := by
  have hK := S.model.isCompact_central
  have hsub : closure (S.component i) ⊆ S.model.fibre 0 :=
    closure_minimal (S.vertical i) hK.isClosed
  have hc : closure (S.component i) ⊆ ⋃ D : S.DivisorPatch i, D.inner := by
    intro x hx
    obtain ⟨P, hP, _⟩ := S.exists_polydisc (hsub hx) univ_mem
    have hm : x ∈ P.map '' ball 0 1 := ⟨0, mem_ball_self zero_lt_one, hP⟩
    have ho : IsOpen (P.map '' ball 0 1) :=
      P.map.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans P.source)
    obtain ⟨_, ⟨z, hz, rfl⟩, hzi⟩ := _root_.mem_closure_iff.mp hx _ ho hm
    obtain ⟨k, hk, _⟩ := (P.branches z (ball_subset_closedBall hz) i).mp hzi
    exact mem_iUnion.mpr ⟨⟨P, k, hk⟩, 0, mem_ball_self (by norm_num), hP⟩
  obtain ⟨s, hs⟩ := (hK.of_isClosed_subset isClosed_closure hsub).elim_finite_subcover
    DivisorPatch.inner (fun D => D.inner_open) hc
  exact ⟨s, subset_closure.trans hs⟩

end DivisorPatch

end UniformSkoda.Snc.Family
