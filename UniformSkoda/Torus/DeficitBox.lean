module

public import UniformSkoda.Torus.Box
public import UniformSkoda.Torus.Centre
public import UniformSkoda.ScaleAverage

/-!
# Controlling all torus averages by one logarithmic box

Li, Lemmas 2.2 and 2.6, and Analysis & PDE p. 2253. Integrate the
two chords through the barycentre in the radial variables. This needs
an integral bound on **one** box in the original chart. No integrability
on an individual torus, even the central one, is assumed.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory PshLines
open scoped Topology ENNReal

namespace UniformSkoda.Torus

variable {p q : ℕ} {s : ℂ} {v : LogSpace p q → EReal} {M : ℝ}

/-- The normalization of the angular and transverse integrals together.
Use the integral of one to identify the volumes also when a dimension
is zero. -/
theorem normalized_integral_box (r : Fin p → ℝ)
    {f : LogSpace p q → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a in closedBall (0 : Fin p → ℝ) 1,
      (discVolume q (1/4))⁻¹ * ∫⁻ w in ball (0 : Fin q → ℂ) (1/4),
        ∫⁻ b, f (point (-(r + a)) w b) ∂angular p) * volume (logBox p q) =
    (∫⁻ z in logBox p q, f (polarProjection (shift q r + z))) *
      volume (closedBall (0 : Fin p → ℝ) 1) := by
  have hd := discVolume_pos q (by norm_num : (0 : ℝ) < 1/4)
  have hc : volume (closedBall (0 : Fin p → ℝ) 1) =
      (discVolume q (1/4))⁻¹ *
        ((ENNReal.ofReal (2 * Real.pi) ^ p)⁻¹ * volume (logBox p q)) := by
    have h := integral_box r (f := fun _ : LogSpace p q => (1 : ℝ≥0∞)) measurable_const
    simp only [lintegral_const, Measure.restrict_apply_univ,
      measure_univ, one_mul] at h
    rw [← h]
    change _ = (discVolume q (1/4))⁻¹ * (discVolume q (1/4) * _)
    rw [← mul_assoc, ENNReal.inv_mul_cancel hd.ne' (discVolume_ne_top _ _), one_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hd.ne'), integral_box r hf, hc]
  ac_rfl

/-- The omitted logarithmic coordinate moves by at most `p` units
over the unit radial box. -/
theorem inside_add {T : ℝ} {r : Fin p → ℝ}
    (hr : ∀ i, (p : ℝ) + 2 ≤ depth T r i) {a : Fin p → ℝ} (ha : a ∈ closedBall 0 1) :
    Inside T (r + a) := by
  have h (j : Fin p) : -1 ≤ a j ∧ a j ≤ 1 :=
    abs_le.mp ((norm_le_pi_norm a j).trans (mem_closedBall_zero_iff.mp ha))
  intro i
  cases i with
  | some j =>
    have hj : (p : ℝ) + 2 ≤ r j := hr (some j)
    simp only [depth_some, Pi.add_apply]
    linarith [(h j).1, Nat.cast_nonneg (α := ℝ) p]
  | none =>
    have h0 := hr none
    rw [depth_none] at h0
    have hsum := Finset.sum_le_card_nsmul Finset.univ a 1 (fun i _ => (h i).2)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    simp only [depth_none, Pi.add_apply, Finset.sum_add_distrib]
    linarith

/-- Unnormalized nonnegative integral over one period in every angle
and the full box in the other coordinates. -/
@[expose] def boxDeficit (v : LogSpace p q → EReal) (M : ℝ) (r : Fin p → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in logBox p q, ((M : EReal) - v (polarProjection (shift q r + z))).toENNReal

private theorem measurable_deficit {U : Set (LogSpace p q)} (hU : IsOpen U)
    (hv : PlurisubharmonicOn v U) (hb : ∀ z ∈ U, v z ≤ (M : EReal)) :
    Measurable (U.indicator (fun z => ((M : EReal) - v z).toENNReal)) := by
  apply LowerSemicontinuous.measurable
  intro z a ha
  have hz : z ∈ U := by
    by_contra hn
    rw [indicator_of_notMem hn] at ha
    exact (not_lt_of_ge zero_le) ha
  rw [indicator_of_mem hz] at ha
  have h := lowerSemicontinuousOn_deficit hv.upperSemicontinuousOn hb z hz a ha
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hz)] at h
  filter_upwards [h, hU.eventually_mem hz] with y hy hy'
  rwa [indicator_of_mem hy']

/-- The average of the normalized slice deficits over the radial cube
equals the average of the deficit over the box. Both sides may be infinite. -/
theorem integral_meanDeficit (hs : s ≠ 0)
    (hv : PlurisubharmonicOn v (independentDomain p q s))
    (hb : ∀ z ∈ independentDomain p q s, v z ≤ (M : EReal)) {r : Fin p → ℝ}
    (hr : ∀ i, (p : ℝ) + 2 ≤ depth (logLength s) r i) :
    (∫⁻ a in closedBall (0 : Fin p → ℝ) 1, meanDeficit v M (1/4) (-(r + a))) *
      volume (logBox p q) = boxDeficit v M r * volume (closedBall (0 : Fin p → ℝ) 1) := by
  let f := (independentDomain p q s).indicator (fun z => ((M : EReal) - v z).toENNReal)
  have hf : Measurable f := measurable_deficit (isOpen_independentDomain _ _ _) hv hb
  convert normalized_integral_box r hf using 2
  · refine setLIntegral_congr_fun measurableSet_closedBall fun a ha => ?_
    unfold meanDeficit
    congr 1
    refine setLIntegral_congr_fun measurableSet_ball fun w hw => ?_
    exact lintegral_congr fun b => (indicator_of_mem (point_inside hs (inside_add hr ha) hw b)
      (fun z => ((M : EReal) - v z).toENNReal)).symm
  · refine setLIntegral_congr_fun (isCompact_logBox p q).measurableSet fun z hz => ?_
    have h : polarProjection (shift q r + z) ∈ independentDomain p q s := by
      rw [← mem_preimage, polarProjection_preimage_independentDomain _ _ hs]
      exact shift_logBox_mem_tube hr hz
    exact (indicator_of_mem h (fun z => ((M : EReal) - v z).toENNReal)).symm

/-- The lower threshold on the length needed for the two chords also
places the unit box at the barycentre inside the coordinate domain. -/
theorem centre_depth {T : ℝ} (hT : (2 * (p : ℝ) + 3) * ((p : ℝ) + 1) ≤ T)
    (i : Option (Fin p)) :
    (p : ℝ) + 2 ≤ depth T (Comparison.centre p T) i := by
  rw [Comparison.depth_centre, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) p])
    (by positivity)).trans hT

/-- A single box of radius one around the barycentre controls the
normalized mean on every complete torus of the truncated simplex. -/
theorem meanDeficit_le_centre_box (hs : s ≠ 0)
    (hT : (2 * (p : ℝ) + 3) * ((p : ℝ) + 1) ≤ logLength s)
    (hv : PlurisubharmonicOn v (independentDomain p q s))
    (hb : ∀ z ∈ independentDomain p q s, v z ≤ (M : EReal))
    {r : Fin p → ℝ} (hr : Inside (logLength s) r) :
    meanDeficit v M (1/4) (-r) * volume (logBox p q) ≤
      ENNReal.ofReal (2 * ((p : ℝ) + 2)) * boxDeficit v M (Comparison.centre p (logLength s)) := by
  let K := ENNReal.ofReal (2 * ((p : ℝ) + 2))
  have h : meanDeficit v M (1/4) (-r) * volume (closedBall (0 : Fin p → ℝ) 1) ≤
      K * ∫⁻ a in closedBall (0 : Fin p → ℝ) 1,
        meanDeficit v M (1/4) (-(Comparison.centre p (logLength s) + a)) := by
    rw [← setLIntegral_const, ← lintegral_const_mul' _ _ (show K ≠ ∞ from ENNReal.ofReal_ne_top)]
    exact setLIntegral_mono' measurableSet_closedBall fun _ ha =>
      deficit_le_near_centre hs hT hv hb hr ha
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ volume (logBox p q) from zero_le)
  rw [mul_right_comm (meanDeficit _ _ _ _), mul_assoc K, integral_meanDeficit hs hv hb (centre_depth hT),
    ← mul_assoc K] at h'
  exact (ENNReal.mul_le_mul_iff_left (measure_closedBall_pos volume _ zero_lt_one).ne'
    measure_closedBall_lt_top.ne).mp h'

/-- The converse step used in Lemma 2.6. Integrate the uniform mean
estimate over the radial part of any admissible box. -/
theorem boxDeficit_le_of_mean (hs : s ≠ 0)
    (hv : PlurisubharmonicOn v (independentDomain p q s))
    (hb : ∀ z ∈ independentDomain p q s, v z ≤ (M : EReal))
    {C : ℝ≥0∞} (h : ∀ x, Inside (logLength s) x → meanDeficit v M (1/4) (-x) ≤ C)
    {r : Fin p → ℝ} (hr : ∀ i, (p : ℝ) + 2 ≤ depth (logLength s) r i) :
    boxDeficit v M r ≤ C * volume (logBox p q) := by
  have hi : (∫⁻ a in closedBall (0 : Fin p → ℝ) 1, meanDeficit v M (1/4) (-(r + a))) ≤
      C * volume (closedBall (0 : Fin p → ℝ) 1) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_closedBall fun _ ha => h _ (inside_add hr ha)
  have h' := mul_le_mul_of_nonneg_right hi (show 0 ≤ volume (logBox p q) from zero_le)
  rw [integral_meanDeficit hs hv hb hr, mul_right_comm C] at h'
  exact (ENNReal.mul_le_mul_iff_left (measure_closedBall_pos volume _ zero_lt_one).ne'
    measure_closedBall_lt_top.ne).mp h'

end UniformSkoda.Torus
