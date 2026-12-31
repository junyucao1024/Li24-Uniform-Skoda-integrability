module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic

/-!
# Normalization and changes of parameter

For the positive volume in Li (2), normalizing commutes with pushforward
and cancels all positive finite constant factors on each fibre. This includes
the squared norm of the Jacobian of a ramified base change off the central
fibre. The estimate below records explicitly why the denominator lower
bound gives the exponent in Li (4).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace UniformSkoda

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Divide a measure by its total mass as in (2). We prove positivity and
finiteness separately whenever a probability measure is required. -/
@[expose] def normalizedMeasure (μ : Measure X) : Measure X := (μ univ)⁻¹ • μ

theorem normalizedMeasure_probability {μ : Measure X}
    (h0 : 0 < μ univ) (hf : μ univ < ∞) : IsProbabilityMeasure (normalizedMeasure μ) := by
  constructor
  rw [normalizedMeasure, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0.ne' hf.ne]

theorem normalizedMeasure_smul (μ : Measure X) {c : ℝ≥0∞} (h0 : c ≠ 0) (hf : c ≠ ∞) :
    normalizedMeasure (c • μ) = normalizedMeasure μ := by
  rw [normalizedMeasure, normalizedMeasure, smul_apply, smul_eq_mul,
    ENNReal.mul_inv (Or.inl h0) (Or.inl hf), smul_smul, mul_comm c⁻¹,
    ENNReal.inv_mul_cancel_right h0 hf]

/-- Replacing the fibre form by a constant nonzero complex multiple does
not change the normalized volume. -/
theorem normalizedMeasure_norm_sq_smul (μ : Measure X) {c : ℂ} (hc : c ≠ 0) :
    normalizedMeasure (ENNReal.ofReal (‖c‖ ^ 2) • μ) = normalizedMeasure μ :=
  normalizedMeasure_smul μ (ENNReal.ofReal_pos.mpr
    (pow_pos (norm_pos_iff.mpr hc) 2)).ne' ENNReal.ofReal_ne_top

theorem normalizedMeasure_map {μ : Measure X} {f : X → Y} (hf : AEMeasurable f μ) :
    (normalizedMeasure μ).map f = normalizedMeasure (μ.map f) := by
  rw [normalizedMeasure, normalizedMeasure, Measure.map_smul _ hf,
    Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ]

/-- In particular, on an identified fibre the scalar from a change of
base parameter cancels. The scalar may depend on the parameter. -/
theorem normalizedMeasure_map_of_smul {μ : Measure X} {ν : Measure Y}
    {f : X → Y} (hf : AEMeasurable f μ) {c : ℂ} (hc : c ≠ 0)
    (h : μ.map f = ENNReal.ofReal (‖c‖ ^ 2) • ν) :
    (normalizedMeasure μ).map f = normalizedMeasure ν := by
  rw [normalizedMeasure_map hf, h, normalizedMeasure_norm_sq_smul ν hc]

theorem normalizedMeasure_null {μ : Measure X} {s : Set X} (hs : μ s = 0) :
    normalizedMeasure μ s = 0 := by
  rw [normalizedMeasure, smul_apply, hs, smul_zero]

/-- Divide a chart comparison by the total mass, using its lower bound
of order `L ^ m`. This argument uses no real conversion of the integral. -/
theorem normalizedMeasure_lintegral_le {μ : Measure X} {s : Set X} {f : X → ℝ≥0∞}
    {J : ℝ≥0∞} {L B A : ℝ} {m : ℕ} (hL : 0 < L) (hB : 0 < B)
    (hlower : ENNReal.ofReal (B * L ^ m) ≤ μ univ)
    (hchart : (∫⁻ x in s, f x ∂μ) ≤ ENNReal.ofReal A * J) :
    (∫⁻ x in s, f x ∂normalizedMeasure μ) ≤ ENNReal.ofReal (A / B / L ^ m) * J := by
  rw [normalizedMeasure, setLIntegral_smul_measure, smul_eq_mul, div_div,
    ENNReal.ofReal_div_of_pos (mul_pos hB (pow_pos hL m)), ENNReal.div_eq_inv_mul,
    mul_assoc]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr hlower) hchart

end UniformSkoda
