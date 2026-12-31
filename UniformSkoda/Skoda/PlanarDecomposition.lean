module

public import OAI.Analysis.NodalLength.Decomposition

/-!
# Quantitative planar logarithmic decomposition

The positive measure and logarithmic representation are derived from actual
distributional subharmonicity. The sole normalization is an L1 bound.
The parametrix also gives a uniform bound for the harmonic remainder itself.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal ContDiff
open OAI.SharpNodal OAI.SharpNodal.Profiles OAI.SharpNodal.Carleman

namespace Skoda

/-- Distributional subharmonicity on the radius-six ball. -/
@[expose] def PlanarDistributionSubharmonic (w : Plane → ℝ) : Prop :=
  ∀ ψ : Plane → ℝ, Smooth ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Metric.ball 0 6 → (∀ x, 0 ≤ ψ x) →
      0 ≤ ∫ x, w x * euclideanLaplacian ψ x

/-- The fixed compact parametrix bounds the value of the Weyl representative
by the L1 norm of its input. -/
theorem uniform_weyl_value_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Plane → ℝ, Integrable w →
      ∀ x : Plane, ‖weylRepresentative w x‖ ≤ C * ∫ y, ‖w y‖ := by
  let K := fun y : Plane => parametrixKernel (-y)
  have hK : Continuous K := smooth_parametrixKernel.continuous.comp continuous_neg
  have hcK : HasCompactSupport K :=
    compact_parametrixKernel.comp_homeomorph (Homeomorph.neg Plane)
  obtain ⟨B, hB⟩ := hK.norm.bddAbove_range_of_hasCompactSupport hcK.norm
  let M := max 0 B
  have hM : 0 ≤ M := le_max_left _ _
  have hbound : ∀ y, ‖K y‖ ≤ M :=
    fun y => (hB (mem_range_self y)).trans (le_max_right _ _)
  refine ⟨|(2 * Real.pi)⁻¹| * M, mul_nonneg (abs_nonneg _) hM, ?_⟩
  intro w hw x
  rw [weylRepresentative, norm_mul, norm_neg, Real.norm_eq_abs]
  calc
    _ ≤ |(2 * Real.pi)⁻¹| * (M * ∫ y, ‖w y‖) :=
      mul_le_mul_of_nonneg_left (norm_rconv_le hw hK hcK hbound x) (abs_nonneg _)
    _ = _ := by ring

/-- An L1-normalized subharmonic function is, on the radius-three ball,
a logarithmic potential of uniformly bounded mass plus a uniformly bounded
smooth harmonic function. All constants are independent of `w`. -/
theorem planar_decomposition_of_L1 :
    ∃ M H : ℝ, 0 ≤ M ∧ 0 ≤ H ∧ ∀ w : Plane → ℝ,
      Integrable w → (∫ x, ‖w x‖) ≤ 1 → PlanarDistributionSubharmonic w →
      ∃ ν : Measure Plane, IsFiniteMeasure ν ∧
        (∀ᵐ z ∂ν, ‖z‖ < 4) ∧ ν.real univ ≤ M ∧
        ∃ h : Plane → ℝ, Smooth h ∧
          (∀ x ∈ Metric.ball (0 : Plane) 3, euclideanLaplacian h x = 0) ∧
          (∀ᵐ x : Plane, x ∈ Metric.ball (0 : Plane) 3 →
            w x = h x + aeLogPotential ν x) ∧ (∀ x, ‖h x‖ ≤ H) := by
  obtain ⟨Cμ, hCμ, hmeasure⟩ := local_positive_measure_uniform
  obtain ⟨Ck, hCk, hkernel⟩ := uniform_weyl_value_bound
  let M := (2 * Real.pi)⁻¹ * Cμ
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let L := ∫ x in Metric.ball (0 : Plane) 8, ‖Real.log ‖x‖‖
  have hL : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  let H := Ck * (1 + M * L)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨M, H, hM, hH, ?_⟩
  intro w hw hnorm hsub
  obtain ⟨μ, _hμ, hmass, hrep⟩ := hmeasure w hw hsub
  have hmass' : μ (Metric.closedBall (0 : Plane) 5) ≤ ENNReal.ofReal Cμ :=
    hmass.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  let ν := normalizedRiesz μ
  have hν : IsFiniteMeasure ν := normalizedRiesz_finite hmass'
  let := hν
  have hs : ∀ᵐ z ∂ν, ‖z‖ < 4 := normalizedRiesz_support μ
  have hνmass : ν.real univ ≤ M := normalizedRiesz_mass hCμ hmass'
  have hwrep (ψ : Plane → ℝ) (hψ : Smooth ψ) (hcψ : HasCompactSupport ψ)
      (hsψ : tsupport ψ ⊆ Metric.ball (0 : Plane) 4) :
      (∫ x, w x * euclideanLaplacian ψ x) = 2 * Real.pi * (∫ x, ψ x ∂ν) := by
    rw [normalizedRiesz_test μ hsψ]
    exact (hrep ψ hψ hcψ
      (hsψ.trans (Metric.ball_subset_ball (by norm_num : (4 : ℝ) ≤ 11 / 2)))).symm
  let d := (Metric.ball (0 : Plane) 4).indicator (fun x => w x - aeLogPotential ν x)
  have hd : Integrable d := potential_difference_integrable hw ν hs
  have hweak : WeakHarmonicOn d (Metric.ball (0 : Plane) 4) :=
    potential_difference_weakHarmonic hw ν hs hwrep
  have hdnorm : (∫ x, ‖d x‖) ≤ 1 + M * L := by
    exact (potential_difference_norm_bound hw ν hs).trans
      (add_le_add hnorm (by
        simpa only [show (4 + 4 : ℝ) = 8 by norm_num] using
          mul_le_mul_of_nonneg_right hνmass hL))
  refine ⟨ν, hν, hs, hνmass, weylRepresentative d, smooth_weylRepresentative hd,
    weylRepresentative_harmonic hd hweak, ?_, ?_⟩
  · filter_upwards [weylRepresentative_ae hd hweak] with x hx hm
    have h4 : x ∈ Metric.ball (0 : Plane) 4 :=
      Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) hm
    have he := hx hm
    change (Metric.ball (0 : Plane) 4).indicator
      (fun x => w x - aeLogPotential ν x) x = weylRepresentative d x at he
    rw [indicator_of_mem h4] at he
    linarith
  · intro x
    exact (hkernel d hd x).trans (mul_le_mul_of_nonneg_left hdnorm hCk)

end Skoda
