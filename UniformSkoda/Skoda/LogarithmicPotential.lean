module

public import UniformSkoda.Skoda.LogPotential
public import UniformSkoda.Skoda.LogKernel
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Uniform exponential integrability of planar logarithmic potentials

The real kernel is exactly `max 0 (log ‖z - w‖⁻¹)`. Real logarithm and
inversion are totalized, so this representative is zero on the diagonal.
The diagonal is negligible for planar Lebesgue measure in the first variable
and any finite measure in the second variable; this is recorded explicitly.

The estimate is uniform over measures supported in a fixed bounded disk.
The constant is the area of the unit disk plus one centered inverse-distance
integral. Finiteness of that singular-kernel integral was proved in `LogKernel`.
-/

public section

set_option autoImplicit false

open Set Metric MeasureTheory
open scoped ENNReal

namespace Skoda

/-- A finite real representative of the positive logarithmic kernel. -/
@[expose] noncomputable def positiveLogKernel (z w : ℂ) : ℝ :=
  max 0 (Real.log ‖z - w‖⁻¹)

theorem positiveLogKernel_nonneg (z w : ℂ) : 0 ≤ positiveLogKernel z w :=
  le_max_left _ _

@[simp] theorem positiveLogKernel_self (z : ℂ) : positiveLogKernel z z = 0 := by
  simp [positiveLogKernel]

theorem measurable_positiveLogKernel :
    Measurable (Function.uncurry positiveLogKernel) := by
  unfold positiveLogKernel Function.uncurry
  fun_prop

/-- The totalized diagonal does not create a false estimate: the comparison
uses the extended inverse-distance kernel, which is infinite at a pole. -/
theorem exp_positiveLogKernel_le (z w : ℂ) :
    ENNReal.ofReal (Real.exp (positiveLogKernel z w)) ≤ 1 + inverseDistance z w := by
  by_cases hzw : z = w
  · subst z
    simp
  have hpos : 0 < ‖z - w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hzw))
  have hreal : Real.exp (positiveLogKernel z w) ≤ 1 + ‖z - w‖⁻¹ := by
    unfold positiveLogKernel
    rcases le_total 0 (Real.log ‖z - w‖⁻¹) with h | h
    · rw [max_eq_right h, Real.exp_log hpos]
      linarith
    · rw [max_eq_left h, Real.exp_zero]
      linarith
  rw [inverseDistance_eq_ofReal_inv hzw]
  convert ENNReal.ofReal_le_ofReal hreal using 1
  rw [ENNReal.ofReal_add (by norm_num) hpos.le, ENNReal.ofReal_one]

/-- The general-radius translation estimate; the unit spatial disk and the
support disk for the measure need not have the same radius. -/
theorem lintegral_inverseDistance_unitBall_le_radius {R : ℝ} {a : ℂ}
    (ha : a ∈ ball 0 R) :
    (∫⁻ z in ball (0 : ℂ) 1, inverseDistance z a) ≤
      ∫⁻ w in ball (0 : ℂ) (R + 1), inverseDistance w 0 := by
  rw [← lintegral_indicator measurableSet_ball]
  calc
    _ ≤ ∫⁻ z : ℂ, (ball (0 : ℂ) (R + 1)).indicator
        (fun w => inverseDistance w 0) (z - a) := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · have hza : z - a ∈ ball (0 : ℂ) (R + 1) := by
          rw [mem_ball, dist_zero_right]
          have hz' : ‖z‖ < 1 := by simpa using hz
          have ha' : ‖a‖ < R := by simpa using ha
          exact (norm_sub_le z a).trans_lt (by linarith)
        simp only [indicator_of_mem hz, indicator_of_mem hza]
        simp [inverseDistance, edist_dist, dist_eq_norm]
      · simp only [indicator_of_notMem hz]
        exact bot_le
    _ = _ := by
      rw [lintegral_sub_right_eq_self, lintegral_indicator measurableSet_ball]

/-- An explicit finite constant independent of the pole and the measure. -/
@[expose] noncomputable def logPotentialBound (R : ℝ) : ℝ≥0∞ :=
  volume (ball (0 : ℂ) 1) + ∫⁻ w in ball (0 : ℂ) (R + 1), inverseDistance w 0

theorem logPotentialBound_lt_top (R : ℝ) : logPotentialBound R < ⊤ := by
  exact ENNReal.add_lt_top.mpr
    ⟨measure_ball_lt_top, lintegral_inverseDistance_zero_ball_lt_top (R + 1)⟩

theorem lintegral_exp_positiveLogKernel_le {R : ℝ} {w : ℂ}
    (hw : w ∈ ball 0 R) :
    (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (positiveLogKernel z w))) ≤
      logPotentialBound R := by
  calc
    _ ≤ ∫⁻ z in ball (0 : ℂ) 1, 1 + inverseDistance z w :=
      lintegral_mono (fun z => exp_positiveLogKernel_le z w)
    _ = volume (ball (0 : ℂ) 1) +
        ∫⁻ z in ball (0 : ℂ) 1, inverseDistance z w := by
      rw [lintegral_add_left measurable_const]
      simp
    _ ≤ _ := add_le_add_right (lintegral_inverseDistance_unitBall_le_radius hw) _

/-- For almost every spatial point the measure does not charge that point.
This justifies replacing a logarithmic pole by its finite real representative
inside the measure integral. No nonatomic hypothesis on `ν` is imposed. -/
theorem ae_ae_off_diagonal (ν : Measure ℂ) [SFinite ν] :
    ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1), ∀ᵐ w ∂ν, z ≠ w := by
  apply (Measure.ae_ae_comm (μ := volume.restrict (ball (0 : ℂ) 1)) (ν := ν)
    (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).mpr
  exact Filter.Eventually.of_forall fun w => ae_restrict_of_ae (volume.ae_ne w)

/-- The actual real integral of the stated logarithmic kernel. Integrability
at almost every spatial point is established by the following theorem. -/
@[expose] noncomputable def positiveLogPotential (ν : Measure ℂ) (z : ℂ) : ℝ :=
  ∫ w, positiveLogKernel z w ∂ν

theorem measurable_positiveLogPotential (ν : Measure ℂ) [SFinite ν] :
    Measurable (positiveLogPotential ν) :=
  measurable_positiveLogKernel.stronglyMeasurable.integral_prod_right.measurable

theorem positiveLogPotential_nonneg (ν : Measure ℂ) (z : ℂ) :
    0 ≤ positiveLogPotential ν z := integral_nonneg (positiveLogKernel_nonneg z)

/-- Uniform logarithmic-potential estimate for every probability measure
carried by the support disk. Both integrability and the estimate are derived. -/
theorem probability_logPotential_bound (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {R : ℝ} (hsupport : ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) R) :
    (∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1), Integrable (positiveLogKernel z) ν) ∧
      (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (positiveLogPotential ν z))) ≤
        logPotentialBound R := by
  apply UniformSkodaSkoda.exponential_potential_bound measurable_positiveLogKernel
    positiveLogKernel_nonneg (logPotentialBound_lt_top R)
  exact hsupport.mono (fun _ hw => lintegral_exp_positiveLogKernel_le hw)

/-- Smaller nonnegative coefficients satisfy the same uniform bound. -/
theorem probability_logPotential_coefficient_bound (ν : Measure ℂ)
    [IsProbabilityMeasure ν] {R : ℝ}
    (hsupport : ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) R)
    {θ : ℝ} (_hθ : 0 ≤ θ) (hθone : θ ≤ 1) :
    (∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal (Real.exp (θ * positiveLogPotential ν z))) ≤ logPotentialBound R := by
  apply le_trans _ (probability_logPotential_bound ν hsupport).2
  apply lintegral_mono
  intro z
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact mul_le_of_le_one_left (positiveLogPotential_nonneg ν z) hθone

/-- Genuine exponential integrability, with the same constants as the
nonnegative-integral estimate. -/
theorem probability_integrable_exp_logPotential (ν : Measure ℂ)
    [IsProbabilityMeasure ν] {R : ℝ}
    (hsupport : ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) R)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθone : θ ≤ 1) :
    IntegrableOn (fun z => Real.exp (θ * positiveLogPotential ν z)) (ball (0 : ℂ) 1) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_positiveLogPotential ν).const_mul θ).exp.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => (Real.exp_pos _).le))).mp
  exact ((probability_logPotential_coefficient_bound ν hsupport hθ hθone).trans_lt
    (logPotentialBound_lt_top R)).ne

/-- Normalization extends the estimate to finite measures. The coefficient
times the supplied mass bound is at most one; the zero measure is included. -/
theorem finite_logPotential_bound (ν : Measure ℂ) [IsFiniteMeasure ν]
    {R M θ : ℝ} (hsupport : ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) R)
    (hmass : ν.real univ ≤ M) (hθ : 0 ≤ θ) (hθM : θ * M ≤ 1) :
    (∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1), Integrable (positiveLogKernel z) ν) ∧
      (∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (Real.exp (θ * positiveLogPotential ν z))) ≤ logPotentialBound R := by
  by_cases hν : ν = 0
  · subst ν
    constructor
    · exact Filter.Eventually.of_forall fun _ => integrable_zero_measure
    · simp [positiveLogPotential, logPotentialBound]
  have hmass0 : ν univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hν
  have hmasstop : ν univ ≠ ⊤ := measure_ne_top ν univ
  let p : Measure ℂ := (ν univ)⁻¹ • ν
  have hp : IsProbabilityMeasure p := by
    constructor
    change (ν univ)⁻¹ * ν univ = 1
    exact ENNReal.inv_mul_cancel hmass0 hmasstop
  let _ : IsProbabilityMeasure p := hp
  have hpsupport : ∀ᵐ w ∂p, w ∈ ball (0 : ℂ) R :=
    Measure.ae_smul_measure hsupport _
  have hmpos : 0 < ν.real univ := ENNReal.toReal_pos hmass0 hmasstop
  have hm0 : (ν univ).toReal ≠ 0 := ne_of_gt hmpos
  have hθm : θ * ν.real univ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hmass hθ).trans hθM
  have hi := (probability_logPotential_bound p hpsupport).1
  have hb := probability_logPotential_coefficient_bound p hpsupport
    (mul_nonneg hθ hmpos.le) hθm
  have hpotential (z : ℂ) :
      (θ * ν.real univ) * positiveLogPotential p z = θ * positiveLogPotential ν z := by
    simp only [positiveLogPotential, p, integral_smul_measure, ENNReal.toReal_inv,
      smul_eq_mul, Measure.real]
    field_simp [hm0]
  refine ⟨hi.mono (fun z hz => integrable_average.mp hz), ?_⟩
  simpa only [hpotential] using hb

/-- The finite-measure exponential estimate also gives actual integrability. -/
theorem finite_integrable_exp_logPotential (ν : Measure ℂ) [IsFiniteMeasure ν]
    {R M θ : ℝ} (hsupport : ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) R)
    (hmass : ν.real univ ≤ M) (hθ : 0 ≤ θ) (hθM : θ * M ≤ 1) :
    IntegrableOn (fun z => Real.exp (θ * positiveLogPotential ν z)) (ball (0 : ℂ) 1) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_positiveLogPotential ν).const_mul θ).exp.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => (Real.exp_pos _).le))).mp
  exact (((finite_logPotential_bound ν hsupport hmass hθ hθM).2).trans_lt
    (logPotentialBound_lt_top R)).ne

/-- The lower bound on a harmonic remainder contributes only a constant
factor to the logarithmic-potential estimate. -/
theorem finite_exp_bound_of_logPotential_majorant (ν : Measure ℂ) [IsFiniteMeasure ν]
    {R M θ : ℝ} (hsupport : ∀ᵐ w ∂ν, w ∈ ball (0 : ℂ) R)
    (hmass : ν.real univ ≤ M) (hθ : 0 ≤ θ) (hθM : θ * M ≤ 1)
    {g : ℂ → ℝ} {A : ℝ}
    (hg : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      g z ≤ A + θ * positiveLogPotential ν z) :
    (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp (g z))) ≤
      ENNReal.ofReal (Real.exp A) * logPotentialBound R := by
  calc
    _ ≤ ∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (Real.exp (A + θ * positiveLogPotential ν z)) := by
      apply lintegral_mono_ae
      filter_upwards [hg] with z hz
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hz)
    _ = ENNReal.ofReal (Real.exp A) *
        ∫⁻ z in ball (0 : ℂ) 1,
          ENNReal.ofReal (Real.exp (θ * positiveLogPotential ν z)) := by
      simp_rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos A).le]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (finite_logPotential_bound ν hsupport hmass hθ hθM).2 _

end Skoda
