module

public import UniformSkoda.Torus.Orbit
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The normalized torus and transverse average of Li, Lemma 2.2

The transverse polydisc carries normalized Lebesgue measure. For unit
radius this contributes `π⁻ᑫ` with respect to Lebesgue measure, just as
the factor `(2π)⁻ᑫ` times the product of `i dz ∧ d z̄` in the paper.
We define the extended-real mean using a finite upper bound on a slice
and check that the answer is independent of this bound.
-/

public section
noncomputable section

open Set Filter Metric Topology MeasureTheory PshLines
open scoped ENNReal

namespace UniformSkoda.Torus

variable {p q : ℕ}

/-- Lebesgue volume of the transverse open polydisc. -/
@[expose] def discVolume (q : ℕ) (r : ℝ) : ℝ≥0∞ :=
  volume (ball (0 : Fin q → ℂ) r)

theorem discVolume_pos (q : ℕ) {r : ℝ} (hr : 0 < r) : 0 < discVolume q r :=
  measure_ball_pos volume _ hr

theorem discVolume_ne_top (q : ℕ) (r : ℝ) : discVolume q r ≠ ∞ :=
  measure_ball_lt_top.ne

theorem discVolume_eq (q : ℕ) {r : ℝ} (hr : 0 < r) :
    discVolume q r = (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) ^ q := by
  rw [discVolume, volume_pi_ball _ hr]
  simp [Complex.volume_ball, ← NNReal.coe_real_pi]

/-- The normalized integral of the deficit below `M`, first over phases
and then over the transverse open polydisc. -/
@[expose] def meanDeficit (u : LogSpace p q → EReal) (M r : ℝ) (x : Fin p → ℝ) : ℝ≥0∞ :=
  (discVolume q r)⁻¹ * ∫⁻ w in ball 0 r, phaseDeficit u M x w

/-- The extended-real mean on a slice bounded above. The slice supremum
provides a reference height. It is converted to zero for an all-pole
slice, in which case the integral of the deficit is still infinite. -/
@[expose] def average (u : LogSpace p q → EReal) (r : ℝ) (x : Fin p → ℝ) : EReal :=
  let M := (⨆ w ∈ ball (0 : Fin q → ℂ) r, ⨆ a, u (point x w a)).toReal
  (M : EReal) - meanDeficit u M r x

variable {u : LogSpace p q → EReal} {U : Set (LogSpace p q)}
    {x y : Fin p → ℝ} {M r t : ℝ}

/-- Real angular coordinates and Lebesgue measure on the transverse
polydisc give the integral with all normalizing factors explicit. -/
theorem meanDeficit_eq_integral (hr : 0 < r) (hu : PlurisubharmonicOn u U)
    (hs : ∀ w ∈ ball 0 r, ∀ a, point x w a ∈ U) (M : ℝ) :
    meanDeficit u M r x =
      ((ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) ^ q)⁻¹ *
      (ENNReal.ofReal (2 * Real.pi) ^ p)⁻¹ *
      ∫⁻ w in ball 0 r, ∫⁻ θ in angleBox p, ((M : EReal) -
        u (fun i => Complex.exp ((x i : ℂ) + (θ i : ℂ) * Complex.I), w)).toENNReal := by
  rw [meanDeficit, discVolume_eq _ hr, mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by positivity))]
  exact setLIntegral_congr_fun measurableSet_ball fun w hw =>
    phaseDeficit_eq_integral hu (hs w hw) M

/-- Changing the finite reference height adds the same finite constant
to the normalized deficit. -/
theorem meanDeficit_shift (hr : 0 < r)
    (hm : ∀ w ∈ ball 0 r, ∀ a, u (point x w a) ≤ (M : EReal))
    {b : ℝ} (hb : 0 ≤ b) :
    meanDeficit u (M + b) r x = ENNReal.ofReal b + meanDeficit u M r x := by
  have he : (∫⁻ w in ball 0 r, phaseDeficit u (M + b) x w) =
      ∫⁻ w in ball 0 r, ENNReal.ofReal b + phaseDeficit u M x w :=
    setLIntegral_congr_fun measurableSet_ball fun w hw => phaseDeficit_shift (hm w hw) hb
  unfold meanDeficit
  rw [he, lintegral_add_left measurable_const, setLIntegral_const, mul_add]
  congr 1
  change (discVolume q r)⁻¹ * (ENNReal.ofReal b * discVolume q r) = _
  rw [mul_comm (ENNReal.ofReal b), ← mul_assoc,
    ENNReal.inv_mul_cancel (discVolume_pos _ hr).ne' (discVolume_ne_top _ _), one_mul]

private theorem shift_cancel (hr : 0 < r)
    (hm : ∀ w ∈ ball 0 r, ∀ a, u (point x w a) ≤ (M : EReal))
    {N : ℝ} (hN : M ≤ N) :
    (N : EReal) - meanDeficit u N r x = (M : EReal) - meanDeficit u M r x := by
  let b := N - M
  have hb : 0 ≤ b := sub_nonneg.mpr hN
  have he : N = M + b := by unfold b; ring
  rw [he, meanDeficit_shift hr hm hb, EReal.coe_add, EReal.coe_ennreal_add,
    EReal.coe_ennreal_ofReal, max_eq_left hb, add_comm (b : EReal),
    EReal.add_sub_add_comm (.inl (EReal.coe_ennreal_ne_bot _)) (.inr (EReal.coe_ne_bot b)),
    ← EReal.coe_sub, sub_self, EReal.coe_zero, add_zero]

/-- Any finite upper bound may be used to compute the same average. -/
theorem average_eq (hr : 0 < r)
    (hm : ∀ w ∈ ball 0 r, ∀ a, u (point x w a) ≤ (M : EReal)) :
    average u r x = (M : EReal) - meanDeficit u M r x := by
  let S := ⨆ w ∈ ball (0 : Fin q → ℂ) r, ⨆ a, u (point x w a)
  have hs : S ≤ M := iSup_le fun w => iSup_le fun hw => iSup_le (hm w hw)
  have htop : S ≠ ⊤ := ne_top_of_lt (hs.trans_lt (EReal.coe_lt_top _))
  have hbound (w) (hw : w ∈ ball (0 : Fin q → ℂ) r) (a) :
      u (point x w a) ≤ (S.toReal : EReal) := by
    refine le_trans ?_ (EReal.le_coe_toReal htop)
    exact le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le a le_rfl))
  rcases le_total S.toReal M with h | h
  · exact (shift_cancel hr hbound h).symm
  · exact shift_cancel hr hm h

/-- A slice entirely contained in the polar set has mean minus infinity. -/
theorem average_eq_bot (hr : 0 < r)
    (h : ∀ w ∈ ball 0 r, ∀ a, u (point x w a) = ⊥) : average u r x = ⊥ := by
  have hm (w) (hw : w ∈ ball 0 r) (a) : u (point x w a) ≤ ((0 : ℝ) : EReal) :=
    (h w hw a).le.trans bot_le
  have he : (∫⁻ w in ball 0 r, phaseDeficit u 0 x w) =
      ∫⁻ _ : Fin q → ℂ in ball 0 r, (∞ : ℝ≥0∞) := by
    apply setLIntegral_congr_fun measurableSet_ball
    intro w hw
    simp [phaseDeficit, h w hw]
  rw [average_eq hr hm, meanDeficit, he, setLIntegral_const]
  change ((0 : ℝ) : EReal) - ((discVolume q r)⁻¹ * (∞ * discVolume q r) : ℝ≥0∞) = _
  rw [ENNReal.top_mul (discVolume_pos _ hr).ne',
    ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (discVolume_ne_top _ _))]
  simp

/-- The concavity inequality for the full normalized deficit. -/
theorem meanDeficit_chord (hU : IsOpen U) (hu : PlurisubharmonicOn u U)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball 0 r, ∀ a, point (mix x y s) w a ∈ U)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball 0 r, ∀ a,
      u (point (mix x y s) w a) ≤ (M : EReal))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - t) * meanDeficit u M r x + ENNReal.ofReal t * meanDeficit u M r y ≤
      meanDeficit u M r (mix x y t) := by
  unfold meanDeficit
  rw [mul_left_comm (ENNReal.ofReal (1 - t)), mul_left_comm (ENNReal.ofReal t), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ zero_le
  refine le_trans (add_le_add (lintegral_const_mul_le _ _) (lintegral_const_mul_le _ _))
    ((le_lintegral_add _ _).trans (setLIntegral_mono' measurableSet_ball ?_))
  intro w hw
  exact phaseDeficit_chord hU hu (fun s h => hs s h w hw) (fun s h => hm s h w hw) ht

end UniformSkoda.Torus
