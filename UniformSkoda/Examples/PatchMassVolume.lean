module

public import UniformSkoda.ScaleAverageGeometry
public import UniformSkoda.ScaleAverageGrid
public import UniformSkoda.WeightedLower

/-!
# Logarithmic mass in a fixed compact coordinate region

Li §2.6, (4) with all weights zero. For a full polydisc of radius
one half and equation `a z₀ ⋯ zₚ = t`, the logarithmic mass in
independent Cartesian coordinates is comparable to `logLength t ^ p`.
The lower bound comes from a grid inside the core. The upper estimate
uses the larger grid up to the prescribed chart margin.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

variable {p q : ℕ}

/-- Exact logarithmic volume of an independent coordinate region. -/
theorem logMeasure_cartesianMargin (p q : ℕ) {s : ℂ} (hs : s ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    logMeasure p q (cartesianMargin p q s R) =
      volume (marginBox p q (logLength s) (-Real.log R) R) := by
  have hm := measurableSet_cartesianMargin p q s R
  rw [logMeasure, withDensity_apply _ hm, ← preimage_cartesianMargin_inter_angularBox p q hs hR]
  simpa only [mul_one, setLIntegral_one] using
    (lintegral_polarProjection_restrict hm (fun _ => 1)).symm

private theorem half_scale_in_ball (q : ℕ) (T : ℝ) (r : Fin p → ℝ) :
    marginScale q T (-Real.log (1/2)) (1/2) (p + 1 : ℝ) r ⊆
      ball (shift q r) ((p : ℝ) + 2 + Real.pi) := by
  intro z hz
  rw [mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
  constructor
  · have hle : ‖(z - shift q r).1‖ ≤ (p : ℝ) + 1 + Real.pi := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro j
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [shift, Prod.fst_sub, Pi.sub_apply, Complex.sub_re, Complex.ofReal_re,
        Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact add_le_add (hz.1 (some j)).2 (hz.2.1 j)
    linarith
  · simpa [shift] using hz.2.2.trans_lt
      (by linarith [Nat.cast_nonneg (α := ℝ) p, Real.pi_pos] :
        (1 : ℝ) / 2 < p + 2 + Real.pi)

private theorem half_margin_upper (p q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      volume (marginBox p q T (-Real.log (1/2)) (1/2)) ≤ ENNReal.ofReal (C * T ^ p) := by
  let := logSpace_haar p q
  let V := volume (ball (0 : LogSpace p q) ((p : ℝ) + 2 + Real.pi))
  have hf : V ≠ ⊤ := measure_ball_lt_top.ne
  have hv : V ≤ ENNReal.ofReal (V.toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hf]
    exact le_add_of_nonneg_right bot_le
  obtain ⟨C, hC, h⟩ := weighted_marginBox q p (fun _ : Option (Fin p) => 0)
    (fun _ => le_rfl) (by simp) (V.toReal + 1) (by positivity)
  refine ⟨C, hC, fun T hT => ?_⟩
  have hε : 0 ≤ -Real.log (1/2) := (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))).le
  have hu (r : Fin p → ℝ) (_ : ∀ i, 0 ≤ depth T r i) :
      (∫⁻ _z in marginScale q T (-Real.log (1/2)) (1/2) (p + 1 : ℝ) r, (1 : ℝ≥0∞)) ≤
        ENNReal.ofReal (V.toReal + 1) := by
    rw [setLIntegral_one]
    apply (measure_mono (half_scale_in_ball q T r)).trans
    rw [Measure.addHaar_ball_center volume (shift q r)]
    exact hv
  simpa [logWeight] using h T hT _ hε (1/2) (fun _ => 1) hu

private theorem half_margin_lower (p q : ℕ) :
    ∃ T₀ c : ℝ, 0 < c ∧ ∀ T : ℝ, T₀ ≤ T →
      ENNReal.ofReal (c * T ^ p) ≤ volume (marginBox p q T (-Real.log (1/2)) (1/2)) := by
  obtain ⟨T₀, c, hc, h⟩ := weighted_innerBox_lower q p (fun _ : Option (Fin p) => 0)
    (fun _ => le_rfl) (by simp)
  refine ⟨T₀, c, hc, fun T hT => ?_⟩
  have hs : innerBox p q T ⊆ marginBox p q T (-Real.log (1/2)) (1/2) := by
    intro z hz
    refine ⟨fun i => le_trans ?_ (hz.1 i), hz.2.1, hz.2.2.trans (by norm_num)⟩
    rw [one_div, Real.log_inv, neg_neg]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), Nat.cast_nonneg (α := ℝ) p]
  exact le_trans (by simpa [logWeight] using h T hT) (measure_mono hs)

/-- Uniform positive lower and finite upper bounds after removing the
power of the base logarithm, including the case of one component. -/
theorem logMeasure_cartesianMargin_bounds (p q : ℕ) {a : ℂ} (ha : a ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal (c * logLength t ^ p) ≤
        logMeasure p q (cartesianMargin p q (t / a) (1/2)) ∧
      logMeasure p q (cartesianMargin p q (t / a) (1/2)) ≤
        ENNReal.ofReal (C * logLength t ^ p) := by
  obtain ⟨T₀, c, hc, hlo⟩ := half_margin_lower p q
  obtain ⟨C, hC, hhi⟩ := half_margin_upper p q
  refine ⟨c / 2 ^ p, C * 2 ^ p, by positivity, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_logLength.eventually
    (eventually_ge_atTop (2 * |Real.log ‖a‖| + |T₀| + 1))] with t ht hL
  rw [logMeasure_cartesianMargin p q (div_ne_zero ht ha) (by norm_num), logLength_div ht ha]
  have hp : 0 ≤ logLength t := by linarith [abs_nonneg T₀, abs_nonneg (Real.log ‖a‖)]
  have hT : 1 ≤ logLength t + Real.log ‖a‖ := by
    linarith [abs_nonneg T₀, abs_nonneg (Real.log ‖a‖), neg_le_abs (Real.log ‖a‖)]
  have hT' : T₀ ≤ logLength t + Real.log ‖a‖ := by
    linarith [le_abs_self T₀, abs_nonneg (Real.log ‖a‖), neg_le_abs (Real.log ‖a‖)]
  have h₁ : logLength t / 2 ≤ logLength t + Real.log ‖a‖ := by
    linarith [abs_nonneg T₀, neg_le_abs (Real.log ‖a‖)]
  have h₂ : logLength t + Real.log ‖a‖ ≤ 2 * logLength t := by
    linarith [abs_nonneg T₀, abs_nonneg (Real.log ‖a‖), le_abs_self (Real.log ‖a‖)]
  constructor
  · apply le_trans _ (hlo _ hT')
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ p) hc.le)
    rw [div_pow]
    exact le_of_eq (by ring)
  · apply (hhi _ hT).trans
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hT) h₂ p) hC.le).trans
    rw [mul_pow, mul_assoc]

end UniformSkoda
