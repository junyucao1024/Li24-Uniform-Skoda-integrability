module

public import PshLines.PlurisubharmonicPullback
public import Mathlib.Tactic

/-! # Uniform geometry of the affine complex lines

The good center lies within `1/128` of a point in the closed unit ball.
Directions of norm less than `1/32` send the radius-six complex disk into
the closed ball of radius `3/2`, where the uniform upper bound is available.
-/

public section

open Set Metric

namespace Skoda

variable {E : Type*} [NormedAddCommGroup E]

theorem nearby_center_norm_lt {a b : E}
    (hb : b ∈ closedBall (0 : E) 1) (ha : a ∈ ball b (1 / 128)) :
    ‖a‖ < 129 / 128 := by
  have hb' : ‖b‖ ≤ 1 := by simpa using hb
  have ha' : ‖a - b‖ < 1 / 128 := by simpa [dist_eq_norm] using ha
  calc
    ‖a‖ = ‖(a - b) + b‖ := by rw [sub_add_cancel]
    _ ≤ ‖a - b‖ + ‖b‖ := norm_add_le _ _
    _ < 129 / 128 := by linarith

theorem small_ball_subset_two {b : E} (hb : b ∈ closedBall (0 : E) 1) :
    ball b (1 / 128) ⊆ ball (0 : E) 2 := by
  intro a ha
  have h := nearby_center_norm_lt hb ha
  rw [mem_ball, dist_zero_right]
  linarith

/-- The fixed-radius balls used for the interior upper estimate remain in
the original radius-two domain. -/
theorem closedBall_quarter_subset_two {x : E}
    (hx : x ∈ closedBall (0 : E) (3 / 2)) :
    closedBall x (1 / 4) ⊆ ball (0 : E) 2 := by
  intro y hy
  have hx' : dist x 0 ≤ 3 / 2 := hx
  have hy' : dist y x ≤ 1 / 4 := hy
  have htriangle := dist_triangle y x 0
  change dist y 0 < 2
  linarith

variable [NormedSpace ℂ E]

theorem affine_line_mem_closedBall {a b v : E} {z : ℂ}
    (hb : b ∈ closedBall (0 : E) 1) (ha : a ∈ ball b (1 / 128))
    (hv : v ∈ ball (0 : E) (1 / 32)) (hz : z ∈ ball (0 : ℂ) 6) :
    a + z • v ∈ closedBall (0 : E) (3 / 2) := by
  have ha' := nearby_center_norm_lt hb ha
  have hv' : ‖v‖ < 1 / 32 := by simpa using hv
  have hz' : ‖z‖ < 6 := by simpa using hz
  have hm : ‖z‖ * ‖v‖ ≤ 6 * ‖v‖ :=
    mul_le_mul_of_nonneg_right hz'.le (norm_nonneg v)
  have hnorm : ‖a + z • v‖ ≤ ‖a‖ + ‖z‖ * ‖v‖ := by
    simpa only [norm_smul] using norm_add_le a (z • v)
  rw [mem_closedBall, dist_zero_right]
  nlinarith

theorem affine_line_mem_ball_two {a b v : E} {z : ℂ}
    (hb : b ∈ closedBall (0 : E) 1) (ha : a ∈ ball b (1 / 128))
    (hv : v ∈ ball (0 : E) (1 / 32)) (hz : z ∈ ball (0 : ℂ) 6) :
    a + z • v ∈ ball (0 : E) 2 :=
  (closedBall_subset_ball (by norm_num : (3 : ℝ) / 2 < 2))
    (affine_line_mem_closedBall hb ha hv hz)

/-- The PSH condition on each affine line is derived by complex affine
pullback; no separate subharmonicity hypothesis on the slices is imposed. -/
theorem psh_affine_line {u : E → EReal}
    (hu : PshLines.PlurisubharmonicOn u (ball 0 2)) {a b v : E}
    (hb : b ∈ closedBall (0 : E) 1) (ha : a ∈ ball b (1 / 128))
    (hv : v ∈ ball (0 : E) (1 / 32)) :
    PshLines.PlurisubharmonicOn (fun z : ℂ => u (a + z • v)) (ball 0 6) := by
  have hp := hu.comp_affine (ContinuousLinearMap.toSpanSingleton ℂ v) a
  apply hp.mono
  intro z hz
  exact affine_line_mem_ball_two hb ha hv hz

omit [NormedSpace ℂ E] in
/-- The small ball centered at the fixed cover point is contained in the
ball controlled by complex slicing around the selected good center. -/
theorem ball_subset_good_center_ball {a b : E} (ha : a ∈ ball b (1 / 128)) :
    ball b (1 / 128) ⊆ ball a (1 / 64) := by
  intro x hx
  have ha' : dist b a < 1 / 128 := by simpa only [mem_ball, dist_comm b a] using ha
  have hx' : dist x b < 1 / 128 := hx
  have htriangle := dist_triangle x b a
  change dist x a < 1 / 64
  linarith

end Skoda
