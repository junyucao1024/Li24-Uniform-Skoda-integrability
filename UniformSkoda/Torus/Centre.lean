module

public import UniformSkoda.Torus.Average
public import UniformSkoda.Comparison.Barycentre
public import UniformSkoda.IndependentDomain

/-!
# Torus means near the centre of Li's logarithmic simplex

In the published proof of Lemma 2.6 (Analysis & PDE, p. 2253), the convexity
step uses the centre of the simplex. We compare the deficit at every slice
with that at **each** point in a fixed neighbourhood of the centre. This
allows subsequent integration in the logarithmic radii without first
assuming a finite mean on the central torus.
-/

public section
noncomputable section

open Metric Set PshLines
open scoped ENNReal

namespace UniformSkoda.Torus

variable {p q : ℕ} {s : ℂ}

/-- Each complete torus in the truncated simplex and the transverse
polydisc lies in the original independent Cartesian coordinates. -/
theorem point_inside (hs : s ≠ 0) {r : Fin p → ℝ} (hr : Inside (logLength s) r)
    {w : Fin q → ℂ} (hw : w ∈ ball 0 (1/4)) (b : Phase p) :
    point (-r) w b ∈ independentDomain p q s := by
  have hn (j : Fin p) : (point (-r) w b).1 j ≠ 0 :=
    norm_pos_iff.mp (by rw [norm_point]; exact Real.exp_pos _)
  refine ⟨hn, ?_⟩
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff zero_lt_one]
  refine ⟨fun i => ?_, (mem_ball_zero_iff.mp hw).trans (by norm_num)⟩
  apply (Real.log_neg_iff (norm_pos_iff.mpr (cartesianFibre_ne_zero hs hn i))).mp
  rw [← neg_pos, neg_log_norm_cartesianFibre hs hn]
  simpa only [norm_point, Real.log_exp, Pi.neg_apply, neg_neg, logLength] using
    (zero_lt_one.trans_le (hr i))

/-- The omitted depth can decrease by at most twice the number of
independent radii when the doubled displacement is added. -/
theorem centre_add_double_inside {T : ℝ} (hT : (2 * (p : ℝ) + 3) * ((p : ℝ) + 1) ≤ T)
    {a : Fin p → ℝ} (ha : a ∈ closedBall 0 1) :
    Inside T (Comparison.centre p T + (2 : ℝ) • a) := by
  have h (i : Fin p) : -1 ≤ a i ∧ a i ≤ 1 := by
    apply abs_le.mp
    exact (norm_le_pi_norm a i).trans (mem_closedBall_zero_iff.mp ha)
  have hd : 2 * (p : ℝ) + 3 ≤ T / ((p : ℝ) + 1) := (le_div_iff₀ (by positivity)).mpr hT
  intro i
  cases i with
  | some j =>
    simp only [depth_some, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Comparison.centre]
    linarith [(h j).1, Nat.cast_nonneg (α := ℝ) p]
  | none =>
    have hsum := Finset.sum_le_card_nsmul Finset.univ a 1 (fun i _ => (h i).2)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    have hc := Comparison.depth_centre p T none
    rw [depth_none] at hc
    simp only [depth_none, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith

private theorem mix_neg (x y : Fin p → ℝ) (t : ℝ) :
    mix (-x) (-y) t = -UniformSkoda.mix t x y := by
  funext i
  simp only [mix, UniformSkoda.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  ring

variable {v : LogSpace p q → EReal} {M : ℝ}

/-- Keep just one nonnegative term in the concavity inequality. The
argument is valid even when a mean deficit is infinite. -/
private theorem deficit_le_mix_inv (hs : s ≠ 0)
    (hv : PlurisubharmonicOn v (independentDomain p q s))
    (hb : ∀ z ∈ independentDomain p q s, v z ≤ (M : EReal))
    {x y : Fin p → ℝ} (hx : Inside (logLength s) x) (hy : Inside (logLength s) y)
    {K : ℝ} (hK : 1 ≤ K) :
    meanDeficit v M (1/4) (-x) ≤ ENNReal.ofReal K *
      meanDeficit v M (1/4) (-(UniformSkoda.mix K⁻¹ y x)) := by
  have hK' := zero_lt_one.trans_le hK
  have ht : K⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ hK⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball 0 (1/4), ∀ b,
      point (mix (-y) (-x) t) w b ∈ independentDomain p q s := by
    intro t h w hw b
    rw [mix_neg]
    exact point_inside hs (hy.mix hx h) hw b
  have h := meanDeficit_chord (isOpen_independentDomain p q s) hv hmem
    (fun t ht w hw b => hb _ (hmem t ht w hw b)) ht
  rw [mix_neg] at h
  have h' := mul_le_mul_of_nonneg_left (le_add_self.trans h)
    (show 0 ≤ ENNReal.ofReal K from zero_le)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul hK'.le, mul_inv_cancel₀ hK'.ne',
    ENNReal.ofReal_one, one_mul] at h'

/-- Li, Lemma 2.6. Any logarithmic radius in the truncated simplex is
controlled by every radius within one unit of the centre, with a loss
depending only on the number of independent radii. -/
theorem deficit_le_near_centre (hs : s ≠ 0)
    (hT : (2 * (p : ℝ) + 3) * ((p : ℝ) + 1) ≤ logLength s)
    (hv : PlurisubharmonicOn v (independentDomain p q s))
    (hb : ∀ z ∈ independentDomain p q s, v z ≤ (M : EReal))
    {r : Fin p → ℝ} (hr : Inside (logLength s) r)
    {a : Fin p → ℝ} (ha : a ∈ closedBall 0 1) :
    meanDeficit v M (1/4) (-r) ≤ ENNReal.ofReal (2 * ((p : ℝ) + 2)) *
      meanDeficit v M (1/4) (-(Comparison.centre p (logLength s) + a)) := by
  have hT' : (p : ℝ) + 1 ≤ logLength s := by
    nlinarith [Nat.cast_nonneg (α := ℝ) p]
  obtain ⟨y, hy, he⟩ := Comparison.centre_complement hT' hr
  have h₁ := deficit_le_mix_inv hs hv hb hr hy
    (show 1 ≤ (p : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) p])
  rw [he] at h₁
  have h₂ := deficit_le_mix_inv hs hv hb (Comparison.centre_inside hT')
    (centre_add_double_inside hT ha) (show (1 : ℝ) ≤ 2 by norm_num)
  have he' (c : Fin p → ℝ) : UniformSkoda.mix (2 : ℝ)⁻¹ (c + (2 : ℝ) • a) c = c + a := by
    funext j
    simp only [UniformSkoda.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he'] at h₂
  rw [mul_comm (2 : ℝ), ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ zero_le)

end UniformSkoda.Torus
