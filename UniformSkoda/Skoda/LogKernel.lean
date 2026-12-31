/-
Released under the Apache 2.0 license.

The radial-integrability and translation arguments are adapted from
MingchenXia/pshd-lean, PshLines/PSHD/EuclideanEnergy.lean (Apache 2.0).
Pinned source: commit 0f659d78f788b34592f4df1d951174ecdc3d88e4;
see vendor-licenses/pshd-lean/LICENSE.
The present file specializes them to the complex plane, separates the two
disk radii, and records explicitly the almost-everywhere treatment of poles.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Tactic

/-! # The planar inverse-distance kernel

`inverseDistance z a` is an extended nonnegative number. Its value at `z = a`
is infinity, as required for the exponential of a logarithmic pole.
Real inversion instead takes the value zero there; the two versions agree
almost everywhere because planar Lebesgue measure has no atoms.

This file proves only the kernel estimate used in the local Skoda argument.
It does not assume or assert a representation theorem for subharmonic functions.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Skoda

/-- The exponential of the negative logarithmic kernel, including its pole. -/
@[expose] noncomputable def inverseDistance (z a : ℂ) : ℝ≥0∞ := (edist z a)⁻¹

@[simp] theorem inverseDistance_self (a : ℂ) : inverseDistance a a = ⊤ := by
  simp [inverseDistance]

theorem inverseDistance_eq_ofReal_inv {z a : ℂ} (hza : z ≠ a) :
    inverseDistance z a = ENNReal.ofReal (‖z - a‖⁻¹) := by
  have hpos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  rw [inverseDistance, edist_dist, dist_eq_norm, ENNReal.ofReal_inv_of_pos hpos]

/-- The finite real representative changes only the value at a null singleton. -/
theorem inverseDistance_ae_eq_ofReal_inv (a : ℂ) :
    (fun z => inverseDistance z a) =ᵐ[volume]
      (fun z => ENNReal.ofReal (‖z - a‖⁻¹)) := by
  filter_upwards [volume.ae_ne a] with z hz
  exact inverseDistance_eq_ofReal_inv hz

/-- The inverse-distance singularity is integrable on every bounded planar disk. -/
theorem lintegral_inverseDistance_zero_ball_lt_top (R : ℝ) :
    (∫⁻ z in ball (0 : ℂ) R, inverseDistance z 0) < ⊤ := by
  have hi : IntegrableOn (fun z : ℂ => ‖z‖ ^ (-(1 : ℝ))) (ball 0 R) volume :=
    integrableOn_ball_of_norm_le_rpow
      (by norm_num [Complex.finrank_real_complex])
      (by norm_num [Complex.finrank_real_complex] : (1 : ℝ) < Module.finrank ℝ ℂ)
      (C := 1)
      (Filter.Eventually.of_forall (by
        intro z
        simp [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]))
      ((measurable_norm.pow_const (-(1 : ℝ))).aestronglyMeasurable)
  have heq : (fun z : ℂ => inverseDistance z 0) =ᵐ[volume.restrict (ball 0 R)]
      (fun z => ENNReal.ofReal (‖z‖ ^ (-(1 : ℝ)))) := by
    filter_upwards [ae_restrict_of_ae (inverseDistance_ae_eq_ofReal_inv 0)] with z hz
    simpa [Real.rpow_neg_one] using hz
  rw [lintegral_congr_ae heq]
  exact hi.lintegral_lt_top

/-- A single centered kernel integral controls every pole in the disk of radius two. -/
theorem lintegral_inverseDistance_unitBall_le {a : ℂ} (ha : a ∈ ball 0 2) :
    (∫⁻ z in ball (0 : ℂ) 1, inverseDistance z a) ≤
      ∫⁻ w in ball (0 : ℂ) 3, inverseDistance w 0 := by
  rw [← lintegral_indicator measurableSet_ball]
  calc
    _ ≤ ∫⁻ z : ℂ, (ball (0 : ℂ) 3).indicator
        (fun w => inverseDistance w 0) (z - a) := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · have hza : z - a ∈ ball (0 : ℂ) 3 := by
          rw [mem_ball, dist_zero_right]
          have hz' : ‖z‖ < 1 := by simpa using hz
          have ha' : ‖a‖ < 2 := by simpa using ha
          exact (norm_sub_le z a).trans_lt (by linarith)
        simp only [indicator_of_mem hz, indicator_of_mem hza]
        simp [inverseDistance, edist_dist, dist_eq_norm]
      · simp only [indicator_of_notMem hz]
        exact bot_le
    _ = _ := by
      rw [lintegral_sub_right_eq_self, lintegral_indicator measurableSet_ball]

/-- Uniform finite kernel mass; the constant is chosen before the pole. -/
theorem exists_uniform_inverseDistance_bound :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ a ∈ ball (0 : ℂ) 2,
      (∫⁻ z in ball (0 : ℂ) 1, inverseDistance z a) ≤ K := by
  exact ⟨_, lintegral_inverseDistance_zero_ball_lt_top 3,
    fun _ ha => lintegral_inverseDistance_unitBall_le ha⟩

/-- Real-valued version of the same estimate, with the null pole treated explicitly. -/
theorem exists_uniform_real_inverseDistance_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a ∈ ball (0 : ℂ) 2,
      (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖z - a‖⁻¹)) ≤ ENNReal.ofReal K := by
  obtain ⟨K, hK, hbound⟩ := exists_uniform_inverseDistance_bound
  refine ⟨K.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro a ha
  rw [ENNReal.ofReal_toReal hK.ne]
  rw [← lintegral_congr_ae (ae_restrict_of_ae (inverseDistance_ae_eq_ofReal_inv a))]
  exact hbound a ha

end Skoda
