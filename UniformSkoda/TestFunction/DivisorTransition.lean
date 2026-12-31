module

public import UniformSkoda.TestFunction.DivisorData
import UniformSkoda.Orbifold.Germ

/-!
# Analytic transition units for the branches of an SNC divisor

Li §2.1. Two coordinates naming the same component on overlapping
adapted polydiscs generate the same ideal of germs. Divide the transition
map and its inverse by the corresponding coordinates. Their quotient
factors multiply to one by continuity, including at higher crossings.
A similar uniqueness argument glues smooth real quotients on a chart.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace UniformSkoda.Snc.Family

variable {p q : ℕ}

/-- A continuous identity off a coordinate hyperplane extends to the
centre by varying just the corresponding coordinate. -/
theorem eq_of_coord_ne {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {z : Ambient p q} (k : Option (Fin p)) {f g : Ambient p q → Y}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (he : ∀ᶠ w in 𝓝 z, w.1 k ≠ 0 → f w = g w) : f z = g z := by
  by_cases hz : z.1 k = 0
  · let L := fun t : ℂ => (Function.update z.1 k t, z.2)
    have hL : L 0 = z := Prod.ext (Function.update_eq_self_iff.mpr hz.symm) rfl
    have hc : Continuous L := by
      exact ((continuous_update (A := fun _ => ℂ) k).comp (continuous_const.prodMk continuous_id)).prodMk
        continuous_const
    have ht : Tendsto L (𝓝[≠] 0) (𝓝 z) := by
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa only [hL] using hc.tendsto 0)
    refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp ht) (hg.tendsto.comp ht) ?_
    filter_upwards [ht.eventually he, self_mem_nhdsWithin] with t ht' hne
    exact ht' (by simpa only [L, Function.update_self] using (show t ≠ 0 from hne))
  · exact he.self_of_nhds hz

namespace Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {P Q : S.Polydisc} {z : Ambient P.p P.q} {w : Ambient Q.p Q.q}
    {k : Option (Fin P.p)} {l : Option (Fin Q.p)}

theorem mem_component_iff (P : S.Polydisc) (k : Option (Fin P.p))
    {v : Ambient P.p P.q} (hv : v ∈ closedBall 0 1) :
    P.map v ∈ S.component (P.label k) ↔ v.1 k = 0 := by
  rw [P.branches v hv]
  exact ⟨fun ⟨j, he, hj⟩ => P.label.injective he ▸ hj, fun hk => ⟨k, rfl, hk⟩⟩

/-- Coordinate transition on an overlap, without any manifold
assumption outside the two adapted charts. -/
theorem analyticAt_transition (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (he : P.map z = Q.map w) :
    AnalyticAt ℂ (Q.map.symm ∘ P.map) z :=
  ((Q.inverse w (ball_subset_closedBall hw)).comp_of_eq
    (P.analytic z (ball_subset_closedBall hz)) he).contDiffAt.analyticAt

theorem transition_tendsto (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (he : P.map z = Q.map w) :
    Tendsto (Q.map.symm ∘ P.map) (𝓝 z) (𝓝 w) := by
  have ht := (analyticAt_transition hz hw he).continuousAt.tendsto
  simpa only [Function.comp_apply, he, Q.map.left_inv (Q.source (ball_subset_closedBall hw))]
    using ht

theorem transition_inverse (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (he : P.map z = Q.map w) :
    ∀ᶠ y in 𝓝 z, Q.map (Q.map.symm (P.map y)) = P.map y := by
  have hc := (P.analytic _ (ball_subset_closedBall hz)).continuousAt
  have ht : P.map z ∈ Q.map.target := he ▸ Q.map.map_source
    (Q.source (ball_subset_closedBall hw))
  exact (hc.eventually (Q.map.open_target.eventually_mem ht)).mono
    fun _ hy => Q.map.right_inv hy

private theorem transition_divide (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (he : P.map z = Q.map w) (hkl : P.label k = Q.label l) :
    ∃ u : Ambient P.p P.q → ℂ, AnalyticAt ℂ u z ∧
      ∀ᶠ y in 𝓝 z, (Q.map.symm (P.map y)).1 l = y.1 k * u y := by
  have ha := analyticAt_transition hz hw he
  refine Orbifold.exists_coord_factor k
    ((Reduction.ComplexPoint.analyticAt_proj l _).comp_of_eq
      (analyticAt_fst.comp_of_eq ha rfl) rfl) ?_
  filter_upwards [isOpen_ball.eventually_mem hz,
    (transition_tendsto hz hw he).eventually (isOpen_ball.eventually_mem hw),
    transition_inverse hz hw he] with y hy hv hinv
  intro h
  apply (Q.mem_component_iff l (ball_subset_closedBall hv)).mp
  change Q.map (Q.map.symm (P.map y)) ∈ S.component (Q.label l)
  rw [hinv, ← hkl]
  exact (P.mem_component_iff k (ball_subset_closedBall hy)).mpr h

/-- On an overlap, two coordinates of the same labelled branch
differ by a holomorphic unit, including along deeper strata. -/
theorem transition_unit (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (he : P.map z = Q.map w) (hkl : P.label k = Q.label l) :
    ∃ u : Ambient P.p P.q → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, (Q.map.symm (P.map y)).1 l = y.1 k * u y := by
  obtain ⟨u, hu, heU⟩ := transition_divide hz hw he hkl
  obtain ⟨v, hv, heV⟩ := transition_divide hw hz he.symm hkl.symm
  have ht := transition_tendsto hz hw he
  let F := Q.map.symm ∘ P.map
  have hF : F z = w := by
    simp only [F, Function.comp_apply, he, Q.map.left_inv (Q.source (ball_subset_closedBall hw))]
  have hc : ContinuousAt (v ∘ F) z :=
    (hv.comp_of_eq (analyticAt_transition hz hw he) hF).continuousAt
  have hm : u z * v (F z) = 1 := by
    refine eq_of_coord_ne k (hu.continuousAt.mul hc) continuousAt_const ?_
    filter_upwards [heU, ht.eventually heV, transition_inverse hz hw he,
      isOpen_ball.eventually_mem hz] with y hy hv' hinv hy'
    intro h
    change (P.map.symm (Q.map (Q.map.symm (P.map y)))).1 k = _ at hv'
    rw [hinv, P.map.left_inv (P.source (ball_subset_closedBall hy'))] at hv'
    apply mul_left_cancel₀ h
    change y.1 k * (u y * v (Q.map.symm (P.map y))) = y.1 k * 1
    rw [← mul_assoc, ← hy, mul_one]
    exact hv'.symm
  exact ⟨u, hu, left_ne_zero_of_mul_eq_one hm, heU⟩

end Polydisc

/-- Local positive smooth quotients by a squared coordinate agree on
overlaps by continuity. Their logarithms define a single smooth function
on the whole open set, including on the coordinate hyperplane. -/
theorem exists_smooth_log_factor {U : Set (Ambient p q)} (hU : IsOpen U)
    (k : Option (Fin p)) (F : Ambient p q → ℝ)
    (hloc : ∀ z ∈ U, ∃ a : Ambient p q → ℝ, ContDiffAt ℝ ∞ a z ∧ 0 < a z ∧
      ∀ᶠ y in 𝓝 z, F y = ‖y.1 k‖ ^ 2 * a y) :
    ∃ g : Ambient p q → ℝ, ContDiffOn ℝ ∞ g U ∧
      ∀ z ∈ U, F z = ‖z.1 k‖ ^ 2 * Real.exp (g z) := by
  choose! a ha hp he using hloc
  let b := fun z => a z z
  have hb (z) (hz : z ∈ U) : b =ᶠ[𝓝 z] a z := by
    have hc : ContDiffAt ℝ 0 (a z) z := (ha z hz).of_le (by simp)
    filter_upwards [hU.eventually_mem hz, hc.eventually (by decide),
      (he z hz).eventually_nhds] with w hw hw' hw''
    refine eq_of_coord_ne (f := a w) k (ha w hw).continuousAt hw'.continuousAt ?_
    filter_upwards [he w hw, hw''] with y hy hy'
    intro hn
    exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)) (hy.symm.trans hy')
  refine ⟨Real.log ∘ b, ?_, ?_⟩
  · intro z hz
    exact (((ha z hz).congr_of_eventuallyEq (hb z hz)).log
      (hp z hz).ne').contDiffWithinAt
  · intro z hz
    rw [Function.comp_apply, Real.exp_log (hp z hz)]
    exact (he z hz).self_of_nhds

end UniformSkoda.Snc.Family
