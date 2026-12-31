module

public import PshLines.BallRotation
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scaling nonnegative integrals for complex-line slicing

These identities use nonnegative integrals, so infinite exponential
integrals are allowed while proving their finiteness.
-/

public section

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace Skoda

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem lintegral_ball_real_smul (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ≥0∞) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫⁻ x in ball 0 R, f (r • x) ∂μ) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) *
        ∫⁻ x in ball 0 (r * R), f x ∂μ := by
  let e := (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit : E ≃ₜ E)
  have he (x : E) : e x = r • x := rfl
  have hmem (x : E) : r • x ∈ ball (0 : E) (r * R) ↔ x ∈ ball 0 R := by
    simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_mul_iff_right₀ hr
  have hind (x : E) :
      (ball (0 : E) (r * R)).indicator f (e x) =
        (ball (0 : E) R).indicator (fun x => f (r • x)) x := by
    rw [he]
    by_cases hx : x ∈ ball (0 : E) R
    · simp only [indicator_of_mem hx, indicator_of_mem ((hmem x).mpr hx)]
    · simp only [indicator_of_notMem hx,
        indicator_of_notMem (mt (hmem x).mp hx)]
  calc
    _ = ∫⁻ x, (ball (0 : E) (r * R)).indicator f (e x) ∂μ := by
      simp only [hind, lintegral_indicator measurableSet_ball]
    _ = ∫⁻ x, (ball (0 : E) (r * R)).indicator f x ∂μ.map e :=
      (lintegral_map_equiv _ e.toMeasurableEquiv).symm
    _ = _ := by
      change (∫⁻ x, (ball (0 : E) (r * R)).indicator f x ∂μ.map (fun x => r • x)) = _
      rw [Measure.map_addHaar_smul μ hr.ne', lintegral_smul_measure,
        lintegral_indicator measurableSet_ball]
      simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hr _))]

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

theorem lintegral_ball_complex_smul (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ≥0∞) {z : ℂ} (hz : z ≠ 0) (R : ℝ) :
    (∫⁻ x in ball 0 R, f (z • x) ∂μ) =
      ENNReal.ofReal ((‖z‖ ^ Module.finrank ℝ E)⁻¹) *
        ∫⁻ x in ball 0 (‖z‖ * R), f x ∂μ := by
  let q : ℂ := z / (‖z‖ : ℂ)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hq : ‖q‖ = 1 := by
    dsimp [q]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzpos,
      div_self hzpos.ne']
  have heq (x : E) : ‖z‖ • (q • x) = z • x := by
    rw [← IsScalarTower.algebraMap_smul ℂ ‖z‖ (q • x), smul_smul]
    congr 1
    dsimp [q]
    change (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z
    field_simp [show (‖z‖ : ℂ) ≠ 0 by exact_mod_cast hzpos.ne']
  calc
    _ = ∫⁻ x in ball 0 R, f (‖z‖ • (q • x)) ∂μ := by simp only [heq]
    _ = ∫⁻ x in ball 0 R, f (‖z‖ • x) ∂μ :=
      PshLines.lintegral_ball_smul_of_norm_eq_one μ (fun x => f (‖z‖ • x)) q hq R
    _ = _ := lintegral_ball_real_smul μ f hzpos R

/-- Scaling by a complex number of modulus between `rho` and one controls
the integral on the smaller ball, with no integrability assumption. -/
theorem lintegral_ball_le_complex_slice (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ≥0∞) {z : ℂ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hzlo : ρ ≤ ‖z‖) (hzhi : ‖z‖ ≤ 1) (hR : 0 ≤ R) :
    (∫⁻ x in ball 0 (ρ * R), f x ∂μ) ≤ ∫⁻ x in ball 0 R, f (z • x) ∂μ := by
  have hzpos : 0 < ‖z‖ := hρ.trans_le hzlo
  rw [lintegral_ball_complex_smul μ f (norm_pos_iff.mp hzpos) R]
  have hp : 0 < ‖z‖ ^ Module.finrank ℝ E := pow_pos hzpos _
  have hple : ‖z‖ ^ Module.finrank ℝ E ≤ 1 := pow_le_one₀ hzpos.le hzhi
  have hc : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((‖z‖ ^ Module.finrank ℝ E)⁻¹) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ hp).mpr hple)
  calc
    _ ≤ ∫⁻ x in ball 0 (‖z‖ * R), f x ∂μ :=
      lintegral_mono_set (ball_subset_ball (mul_le_mul_of_nonneg_right hzlo hR))
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_left hc
        (∫⁻ x in ball (0 : E) (‖z‖ * R), f x ∂μ)

@[expose] def slicingAnnulus : Set ℂ := {z | (1 : ℝ) / 2 < ‖z‖ ∧ ‖z‖ < 1}

theorem measurableSet_slicingAnnulus : MeasurableSet slicingAnnulus :=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet

theorem volume_slicingAnnulus_pos : 0 < volume slicingAnnulus := by
  have hopen : IsOpen slicingAnnulus :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  apply hopen.measure_pos volume
  refine ⟨(3 / 4 : ℂ), ?_⟩
  norm_num [slicingAnnulus, Complex.norm_div, Complex.norm_ofNat]

theorem volume_slicingAnnulus_lt_top : volume slicingAnnulus < ⊤ :=
  (measure_mono (show slicingAnnulus ⊆ ball (0 : ℂ) 1 from
    fun z hz => by simpa only [mem_ball, dist_zero_right] using hz.2)).trans_lt measure_ball_lt_top

/-- Integrating uniformly bounded complex-disc slices controls a smaller
ambient ball. This is the measure-theoretic dimension-lifting step. -/
theorem ball_bound_of_complex_slices (μ : Measure E) [μ.IsAddHaarMeasure] [SFinite μ]
    {f : E → ℝ≥0∞} (hf : Measurable f) {R : ℝ} (hR : 0 ≤ R) {K : ℝ≥0∞}
    (hslice : ∀ v ∈ ball (0 : E) R,
      (∫⁻ z in ball (0 : ℂ) 1, f (z • v)) ≤ K) :
    volume slicingAnnulus * (∫⁻ x in ball (0 : E) (R / 2), f x ∂μ) ≤
      μ (ball (0 : E) R) * K := by
  have hm : Measurable (Function.uncurry (fun z : ℂ => fun v : E => f (z • v))) :=
    hf.comp (continuous_fst.smul continuous_snd).measurable
  calc
    _ = ∫⁻ z in slicingAnnulus, ∫⁻ x in ball (0 : E) (R / 2), f x ∂μ := by
      simp [mul_comm]
    _ ≤ ∫⁻ z in slicingAnnulus, ∫⁻ v in ball (0 : E) R, f (z • v) ∂μ := by
      apply setLIntegral_mono' measurableSet_slicingAnnulus
      intro z hz
      simpa only [one_div, inv_mul_eq_div] using
        lintegral_ball_le_complex_slice μ f (by norm_num : (0 : ℝ) < 1 / 2)
          hz.1.le hz.2.le hR
    _ = ∫⁻ v in ball (0 : E) R, (∫⁻ z in slicingAnnulus, f (z • v)) ∂μ :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _v in ball (0 : E) R, K ∂μ := by
      apply setLIntegral_mono' measurableSet_ball
      intro v hv
      exact (lintegral_mono_set (fun (z : ℂ) (hz : z ∈ slicingAnnulus) => by
        simpa only [mem_ball, dist_zero_right] using hz.2)).trans (hslice v hv)
    _ = _ := by simp [mul_comm]

theorem ball_bound_of_complex_slices_div (μ : Measure E)
    [μ.IsAddHaarMeasure] [SFinite μ]
    {f : E → ℝ≥0∞} (hf : Measurable f) {R : ℝ} (hR : 0 ≤ R) {K : ℝ≥0∞}
    (hslice : ∀ v ∈ ball (0 : E) R,
      (∫⁻ z in ball (0 : ℂ) 1, f (z • v)) ≤ K) :
    (∫⁻ x in ball (0 : E) (R / 2), f x ∂μ) ≤
      μ (ball (0 : E) R) * K / volume slicingAnnulus := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl volume_slicingAnnulus_pos.ne')
    (Or.inl volume_slicingAnnulus_lt_top.ne)).mpr
  simpa only [mul_comm] using ball_bound_of_complex_slices μ hf hR hslice

end Skoda
