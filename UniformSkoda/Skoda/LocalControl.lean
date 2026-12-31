module

public import PshLines.BallSubmean
public import Mathlib.Data.EReal.Inv
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Local control from the true extended-real L¹ bound

The normalization uses `EReal.abs`, so infinite values cannot disappear through
`toReal`. The upper bound is obtained from the disc submean inequality, and the
good center is obtained directly by integrating a contrary lower bound.
-/

public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal

namespace Skoda

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

/-- The real ball submean inequality at any finite center. -/
theorem value_mul_measure_le_integral {u : E → EReal} {U : Set E}
    (hu : PshLines.DiscPshOn u U) (μ : Measure E) [μ.IsAddHaarMeasure]
    (a : E) {R : ℝ} (hR : 0 < R) (hB : closedBall a R ⊆ U)
    (ha : u a ≠ ⊥) :
    (u a).toReal * μ.real (ball 0 R) ≤ ∫ x in ball a R, (u x).toReal ∂μ := by
  let : IsFiniteMeasure (μ.restrict (ball a R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C, hC⟩ := hu.exists_compact_upper_bound (isCompact_closedBall a R)
    ⟨a, mem_closedBall_self hR.le⟩ hB
  obtain ⟨hfin, hint, heq⟩ := hu.ae_finite_and_integrableOn_ball μ a hR hB ha
  have hat : u a ≠ ⊤ := hu.ne_top a (hB (mem_closedBall_self hR.le))
  have hca : 0 ≤ C - (u a).toReal := by
    have := hC a (mem_closedBall_self hR.le)
    rw [← EReal.coe_toReal hat ha] at this
    exact sub_nonneg.mpr (EReal.coe_le_coe_iff.mp this)
  have hdnn : 0 ≤ᵐ[μ.restrict (ball a R)] fun x => C - (u x).toReal := by
    filter_upwards [heq, ae_restrict_mem measurableSet_ball] with x hx hxB
    have := hC x (ball_subset_closedBall hxB)
    rw [← hx] at this
    exact sub_nonneg.mpr (EReal.coe_le_coe_iff.mp this)
  have hdi : Integrable (fun x => C - (u x).toReal) (μ.restrict (ball a R)) :=
    (integrable_const C).sub hint
  have hdeq : (∫⁻ x in ball a R, ((C : EReal) - u x).toENNReal ∂μ) =
      ENNReal.ofReal (∫ x in ball a R, C - (u x).toReal ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hdi hdnn]
    apply lintegral_congr_ae
    filter_upwards [heq] with x hx
    rw [← hx, ← EReal.coe_sub, EReal.real_coe_toENNReal, EReal.toReal_coe]
  have hm := hu.ball_deficit_le μ a R C (ball_subset_closedBall.trans hB)
    (fun x hx => hC x (ball_subset_closedBall hx))
  rw [hdeq, ← EReal.coe_toReal hat ha, ← EReal.coe_sub,
    EReal.real_coe_toENNReal] at hm
  have hmreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top) hm
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hdnn), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hca, integral_sub (integrable_const C) hint,
    integral_const] at hmreal
  have hball : (μ.restrict (ball a R)).real univ = μ.real (ball 0 R) := by
    simp [Measure.real, Measure.addHaar_ball_center μ a R]
  rw [hball, smul_eq_mul] at hmreal
  change _ ≤ (μ.real (ball 0 R)) * _ at hmreal
  nlinarith

/-- A genuine L¹ bound controls every interior value, including a possible pole
at the center. -/
theorem pointwise_upper_of_lintegral_abs_le {u : E → EReal} {U : Set E}
    (hu : PshLines.DiscPshOn u U) (μ : Measure E) [μ.IsAddHaarMeasure]
    (a : E) {R : ℝ} (hR : 0 < R) (hB : closedBall a R ⊆ U)
    {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (hI : (∫⁻ x in ball a R, (u x).abs ∂μ) ≤ L) :
    u a ≤ (L.toReal / μ.real (ball 0 R) : ℝ) := by
  by_cases ha : u a = ⊥
  · simp [ha]
  have hat := hu.ne_top a (hB (mem_closedBall_self hR.le))
  obtain ⟨hfin, hint, heq⟩ := hu.ae_finite_and_integrableOn_ball μ a hR hB ha
  have habs : (∫⁻ x in ball a R, ENNReal.ofReal ‖(u x).toReal‖ ∂μ) =
      ∫⁻ x in ball a R, (u x).abs ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [heq] with x hx
    rw [← hx, EReal.abs_def, EReal.toReal_coe, Real.norm_eq_abs]
  have hnorm := norm_integral_le_lintegral_norm (fun x => (u x).toReal)
    (μ := μ.restrict (ball a R))
  rw [habs] at hnorm
  have hi : (∫ x in ball a R, (u x).toReal ∂μ) ≤ L.toReal :=
    (le_abs_self _).trans (hnorm.trans (ENNReal.toReal_mono hL hI))
  have hm := (value_mul_measure_le_integral hu μ a hR hB ha).trans hi
  have hmass : 0 < μ.real (ball (0 : E) R) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 hR).ne' measure_ball_lt_top.ne
  rw [← EReal.coe_toReal hat ha, EReal.coe_le_coe_iff]
  exact (le_div_iff₀ hmass).mpr hm

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [BorelSpace E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
/-- A finite true-L¹ bound supplies a point with small absolute value. No
regularity hypothesis on the potential is required for this selection. -/
theorem exists_finite_center_of_lintegral_abs_le {u : E → EReal}
    (μ : Measure E) (s : Set E) (hs : MeasurableSet s)
    {L : ℝ≥0∞} {H : ℝ} (hH : 0 < H)
    (hI : (∫⁻ x in s, (u x).abs ∂μ) ≤ L)
    (hlarge : L < μ s * ENNReal.ofReal H) :
    ∃ a ∈ s, u a ≠ ⊤ ∧ u a ≠ ⊥ ∧ (-H : ℝ) < u a ∧ u a < (H : ℝ) := by
  have hex : ∃ a ∈ s, (u a).abs < ENNReal.ofReal H := by
    by_contra hn
    push Not at hn
    have hlo : μ s * ENNReal.ofReal H ≤ ∫⁻ x in s, (u x).abs ∂μ := by
      calc
        μ s * ENNReal.ofReal H = ∫⁻ _x in s, ENNReal.ofReal H ∂μ := by
          simp [mul_comm]
        _ ≤ _ := setLIntegral_mono' hs hn
    exact (not_lt_of_ge (hlo.trans hI)) hlarge
  obtain ⟨a, has, ha⟩ := hex
  have hat : u a ≠ ⊤ := by intro h; simp [h] at ha
  have hab : u a ≠ ⊥ := by intro h; simp [h] at ha
  have hreal : |(u a).toReal| < H := by
    rw [← EReal.coe_toReal hat hab, EReal.abs_def] at ha
    exact (ENNReal.ofReal_lt_ofReal_iff hH).mp ha
  refine ⟨a, has, hat, hab, ?_, ?_⟩
  · rw [← EReal.coe_toReal hat hab, EReal.coe_lt_coe_iff]
    exact (abs_lt.mp hreal).1
  · rw [← EReal.coe_toReal hat hab, EReal.coe_lt_coe_iff]
    exact (abs_lt.mp hreal).2

/-- Quantitative upper control on any strictly smaller concentric ball. -/
theorem uniform_upper_on_closedBall {u : E → EReal}
    (μ : Measure E) [μ.IsAddHaarMeasure] {T A R : ℝ}
    (hu : PshLines.DiscPshOn u (ball 0 T)) (hR : 0 < R) (hgap : A + R < T)
    {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (hI : (∫⁻ x in ball 0 T, (u x).abs ∂μ) ≤ L) :
    ∀ a ∈ closedBall (0 : E) A, u a ≤ (L.toReal / μ.real (ball 0 R) : ℝ) := by
  intro a ha
  have hB : closedBall a R ⊆ ball (0 : E) T := by
    intro x hx
    rw [mem_ball]
    calc
      dist x 0 ≤ dist x a + dist a 0 := dist_triangle _ _ _
      _ ≤ R + A := add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp ha)
      _ < T := by linarith
  apply pointwise_upper_of_lintegral_abs_le hu μ a hR hB hL
  exact (lintegral_mono' (Measure.restrict_mono
    (ball_subset_closedBall.trans hB) le_rfl) le_rfl).trans hI

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- An explicit finite center bound, uniform in the center of the ball. -/
theorem exists_good_center_on_ball {u : E → EReal}
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : E) {r : ℝ} (hr : 0 < r)
    {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (hI : (∫⁻ x in ball b r, (u x).abs ∂μ) ≤ L) :
    ∃ a ∈ ball b r, u a ≠ ⊤ ∧ u a ≠ ⊥ ∧
      (-((L.toReal + 1) / μ.real (ball (0 : E) r)) : ℝ) < u a ∧
      u a < ((L.toReal + 1) / μ.real (ball (0 : E) r) : ℝ) := by
  have hm : 0 < μ.real (ball (0 : E) r) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 hr).ne' measure_ball_lt_top.ne
  have hnum : 0 < L.toReal + 1 := by positivity
  apply exists_finite_center_of_lintegral_abs_le μ (ball b r) measurableSet_ball
    (div_pos hnum hm) hI
  apply (ENNReal.toReal_lt_toReal hL
    (ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos hnum hm).le,
    Measure.addHaar_ball_center μ b r]
  change L.toReal < μ.real (ball (0 : E) r) *
    ((L.toReal + 1) / μ.real (ball (0 : E) r))
  rw [mul_div_cancel₀ _ hm.ne']
  linarith

end Skoda
