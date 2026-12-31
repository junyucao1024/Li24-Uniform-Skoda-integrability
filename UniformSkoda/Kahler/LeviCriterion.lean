module

public import UniformSkoda.Forms.Disc
public import UniformSkoda.Integration.Cutoff
public import UniformSkoda.Integration.Mixed
public import PshLines.SmoothPlurisubharmonic

/-!
# The local Levi criterion and the disc submean inequality
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.MongeAmpere

open Metric PshLines UniformSkoda.Integration UniformSkoda.TestFunction
open scoped ContDiff

theorem psh_of_levi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ∀ z ∈ U, ContDiffAt ℝ 2 f z ∧ ∀ v, 0 ≤ levi f z v) :
    PlurisubharmonicOn (fun z => (f z : EReal)) U := by
  intro z hz
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  have hd : ContDiffOn ℝ 2 f U := fun w hw => (hf w hw).1.contDiffWithinAt
  obtain ⟨g, hg, he⟩ := extend_smooth_near (n := 2) (isCompact_closedBall z r) hU hs hd
  have hp : PlurisubharmonicOn (fun w => (g w : EReal)) (ball z r) := by
    apply plurisubharmonicOn_of_levi_nonneg hg isOpen_ball
    intro w hw v
    have hm := ball_subset_closedBall hw
    have hl := (hf w (hs hm)).2 v
    rw [← levi_congr (he w hm), levi_eq_four_mul] at hl
    linarith
  apply (hp z (mem_ball_self hr)).congr
  exact (he z (mem_closedBall_self hr.le)).fun_comp (fun r : ℝ => (r : EReal))

theorem circleSubmean_of_levi {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ}
    (hf : ∀ z ∈ U, ContDiffAt ℝ 2 f z ∧ ∀ v, 0 ≤ levi f z v) :
    CircleSubmeanOn (fun z => (f z : EReal)) U :=
  circleSubmeanOn_of_psh (psh_of_levi hU hf)

end UniformSkoda.MongeAmpere
