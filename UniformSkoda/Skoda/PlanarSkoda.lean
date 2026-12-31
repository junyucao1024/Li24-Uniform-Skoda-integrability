module

public import UniformSkoda.Skoda.PlanarDecomposition
public import UniformSkoda.Skoda.LogarithmicPotential

/-! # The planar local L1-to-exponential estimate -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal ContDiff
open OAI.SharpNodal OAI.SharpNodal.Profiles OAI.SharpNodal.Carleman

namespace Skoda

/-- The logarithmic measure in complex coordinates. -/
def complexLogMeasure (ν : Measure Plane) : Measure ℂ := ν.map planeComplex

instance complexLogMeasure_finite (ν : Measure Plane) [IsFiniteMeasure ν] :
    IsFiniteMeasure (complexLogMeasure ν) := by
  unfold complexLogMeasure
  infer_instance

lemma complexLogMeasure_support (ν : Measure Plane) {R : ℝ}
    (hs : ∀ᵐ z ∂ν, ‖z‖ < R) :
    ∀ᵐ z ∂complexLogMeasure ν, z ∈ Metric.ball (0 : ℂ) R := by
  apply (ae_map_iff planeComplex.continuous.measurable.aemeasurable
    measurableSet_ball).mpr
  simpa only [Metric.mem_ball, dist_zero_right, planeComplex.norm_map] using hs

@[simp] lemma complexLogMeasure_mass (ν : Measure Plane) :
    (complexLogMeasure ν).real univ = ν.real univ := by
  simp [complexLogMeasure, Measure.real,
    Measure.map_apply planeComplex.continuous.measurable MeasurableSet.univ]

lemma positiveLogPotential_complexLogMeasure (ν : Measure Plane) (x : Plane) :
    positiveLogPotential (complexLogMeasure ν) (planeComplex x) =
      ∫ z, max 0 (-Real.log ‖x - z‖) ∂ν := by
  unfold positiveLogPotential complexLogMeasure
  rw [integral_map planeComplex.continuous.measurable.aemeasurable
    measurable_positiveLogKernel.of_uncurry_left.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [positiveLogKernel, ← map_sub, planeComplex.norm_map, Real.log_inv]

lemma neg_logPotential_le_positive (ν : Measure Plane) [IsFiniteMeasure ν]
    {x : Plane} (hi : Integrable (fun z => Real.log ‖x - z‖) ν) :
    -aeLogPotential ν x ≤ positiveLogPotential (complexLogMeasure ν) (planeComplex x) := by
  rw [positiveLogPotential_complexLogMeasure, aeLogPotential, ← integral_neg]
  exact integral_mono hi.neg ((integrable_const (0 : ℝ)).sup hi.neg)
    (fun z => le_max_right _ _)

/-- The logarithmic decomposition and Jensen's inequality give exponential
integrability from a genuine distributional subharmonicity condition and an
L1 bound. The constants are chosen before the function. -/
theorem planar_L1_exponential :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ w : Plane → ℝ,
      Integrable w → (∫ x, ‖w x‖) ≤ 1 → PlanarDistributionSubharmonic w →
      (∫⁻ x in Metric.ball (0 : Plane) 1,
        ENNReal.ofReal (Real.exp (-α * w x))) ≤ ENNReal.ofReal C := by
  obtain ⟨M, H, hM, hH, hdecomp⟩ := planar_decomposition_of_L1
  let α := (M + 1)⁻¹
  have hα : 0 < α := inv_pos.mpr (by linarith)
  have hαM : α * M ≤ 1 := by
    dsimp [α]
    rw [inv_mul_le_iff₀ (by linarith : 0 < M + 1)]
    linarith
  let K := ENNReal.ofReal (Real.exp (α * H)) * logPotentialBound 4
  have hK : K < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (logPotentialBound_lt_top 4)
  refine ⟨α, K.toReal + 1, hα, by positivity, ?_⟩
  intro w hw hnorm hsub
  obtain ⟨ν, hν, hs, hmass, h, _hh, _hharm, hrep, hhbound⟩ :=
    hdecomp w hw hnorm hsub
  let := hν
  have hkernel : (∫⁻ x in Metric.ball (0 : Plane) 1,
      ENNReal.ofReal (Real.exp
        (α * positiveLogPotential (complexLogMeasure ν) (planeComplex x)))) ≤
      logPotentialBound 4 := by
    rw [lintegral_plane_ball_complex]
    simpa only [map_zero, planeComplex.apply_symm_apply] using
      (finite_logPotential_bound (complexLogMeasure ν) (complexLogMeasure_support ν hs)
        (by simpa using hmass) hα.le hαM).2
  have hmajorant : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) 1),
      -α * w x ≤ α * H +
        α * positiveLogPotential (complexLogMeasure ν) (planeComplex x) := by
    filter_upwards [ae_restrict_of_ae hrep, self_mem_ae_restrict measurableSet_ball,
      (logPotential_prod_integrable ν hs 1).prod_right_ae] with x hx hball hi
    have hxrep := hx (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 3) hball)
    have hneg : -h x ≤ H := (neg_le_abs (h x)).trans (by simpa [Real.norm_eq_abs] using hhbound x)
    have hpot := neg_logPotential_le_positive ν hi
    have hscaledh := mul_le_mul_of_nonneg_left hneg hα.le
    have hscaledp := mul_le_mul_of_nonneg_left hpot hα.le
    rw [hxrep]
    nlinarith
  have hbound : (∫⁻ x in Metric.ball (0 : Plane) 1,
      ENNReal.ofReal (Real.exp (-α * w x))) ≤ K := by
    calc
      _ ≤ ∫⁻ x in Metric.ball (0 : Plane) 1,
          ENNReal.ofReal (Real.exp (α * H +
            α * positiveLogPotential (complexLogMeasure ν) (planeComplex x))) := by
        apply lintegral_mono_ae
        filter_upwards [hmajorant] with x hx
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)
      _ = ENNReal.ofReal (Real.exp (α * H)) *
          ∫⁻ x in Metric.ball (0 : Plane) 1,
            ENNReal.ofReal (Real.exp
              (α * positiveLogPotential (complexLogMeasure ν) (planeComplex x))) := by
        simp_rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ K := mul_le_mul_right hkernel _
  exact hbound.trans (by
    calc
      K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hK.ne).symm
      _ ≤ ENNReal.ofReal (K.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith))

/-- In particular the bounded exponential integral is a genuine Bochner
integral, with measurability inherited from the original L1 function. -/
theorem planar_L1_integrable_exponential :
    ∃ α : ℝ, 0 < α ∧ ∀ w : Plane → ℝ,
      Integrable w → (∫ x, ‖w x‖) ≤ 1 → PlanarDistributionSubharmonic w →
      IntegrableOn (fun x => Real.exp (-α * w x)) (Metric.ball (0 : Plane) 1) := by
  obtain ⟨α, C, hα, _hC, hbound⟩ := planar_L1_exponential
  refine ⟨α, hα, ?_⟩
  intro w hw hnorm hsub
  apply (lintegral_ofReal_ne_top_iff_integrable
    (Real.continuous_exp.comp_aestronglyMeasurable
      (hw.aestronglyMeasurable.restrict.const_mul (-α)))
    (Eventually.of_forall (fun x => (Real.exp_pos _).le))).mp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound w hw hnorm hsub)

/-- The same local estimate with an arbitrary prescribed positive L1 bound.
Both constants are chosen before the function; only the exponent changes
under the normalization by `L`. -/
theorem planar_L1_exponential_of_bound (L : ℝ) (hL : 0 < L) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ w : Plane → ℝ,
      Integrable w → (∫ x, ‖w x‖) ≤ L → PlanarDistributionSubharmonic w →
      (∫⁻ x in Metric.ball (0 : Plane) 1,
        ENNReal.ofReal (Real.exp (-α * w x))) ≤ ENNReal.ofReal C := by
  obtain ⟨α, C, hα, hC, hbound⟩ := planar_L1_exponential
  refine ⟨α * L⁻¹, C, mul_pos hα (inv_pos.mpr hL), hC, ?_⟩
  intro w hw hnorm hsub
  let v : Plane → ℝ := fun x => L⁻¹ * w x
  have hv : Integrable v := hw.const_mul L⁻¹
  have hvnorm : (∫ x, ‖v x‖) ≤ 1 := by
    simp only [v, norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hL,
      integral_const_mul]
    exact (inv_mul_le_iff₀ hL).mpr (by simpa using hnorm)
  have hvsub : PlanarDistributionSubharmonic v := by
    intro ψ hψ hcψ hsψ hpψ
    have hpos := hsub ψ hψ hcψ hsψ hpψ
    have he : (∫ x, v x * euclideanLaplacian ψ x) =
        L⁻¹ * ∫ x, w x * euclideanLaplacian ψ x := by
      simp only [v, mul_assoc, integral_const_mul]
    rw [he]
    exact mul_nonneg (inv_nonneg.mpr hL.le) hpos
  have h := hbound v hv hvnorm hvsub
  simpa only [v, neg_mul, mul_assoc] using h

end Skoda
