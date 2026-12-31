module

public import PshLines.PlurisubharmonicIntegrability
public import PshLines.PlurisubharmonicPullback

/-!
# Local integral estimates for singular potentials

A single lower bound at the centre controls the nonnegative deficit on
a ball, including after affine pullback. The integrability statement
also gives almost-everywhere finiteness.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal Topology

namespace UniformSkoda

open PshLines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A center value at least -H bounds the full nonnegative deficit integral.
This is the quantitative local input for a finite chain of balls. -/
theorem localL1_of_center_lower_bound
    {u : E → EReal} {U : Set E} (hu : DiscPshOn u U)
    (μ : Measure E) [μ.IsAddHaarMeasure] (a : E) (R H : ℝ)
    (hBU : ball a R ⊆ U)
    (hzero : ∀ y ∈ ball a R, u y ≤ 0)
    (hcenter : -(H : EReal) ≤ u a) :
    ∫⁻ x in ball a R, (-u x).toENNReal ∂μ ≤
      μ (ball (0 : E) R) * ENNReal.ofReal H := by
  have hmean := hu.ball_deficit_le μ a R 0 hBU (by simpa using hzero)
  have hcenter' : (-u a).toENNReal ≤ ENNReal.ofReal H := by
    calc
      (-u a).toENNReal ≤ (H : EReal).toENNReal :=
        EReal.toENNReal_le_toENNReal
          (by simpa using EReal.neg_le_neg_iff.mpr hcenter)
      _ = ENNReal.ofReal H := EReal.real_coe_toENNReal H
  have hmean' : ∫⁻ x in ball a R, (-u x).toENNReal ∂μ ≤
      μ (ball (0 : E) R) * (-u a).toENNReal := by
    simpa only [EReal.coe_zero, zero_sub] using hmean
  exact hmean'.trans (mul_le_mul_right hcenter' (μ (ball (0 : E) R)))

/-- The finite-center estimate also proves genuine local integrability. -/
theorem localL1_and_integrable
    {u : E → EReal} {U : Set E} (hu : DiscPshOn u U)
    (μ : Measure E) [μ.IsAddHaarMeasure] (a : E) (H : ℝ)
    {R : ℝ} (hR : 0 < R) (hBU : closedBall a R ⊆ U)
    (hzero : ∀ y ∈ ball a R, u y ≤ 0)
    (hcenter : -(H : EReal) ≤ u a) :
    IntegrableOn (fun x => (u x).toReal) (ball a R) μ ∧
      (∀ᵐ x ∂μ.restrict (ball a R), u x ≠ ⊤ ∧ u x ≠ ⊥) ∧
      ∫⁻ x in ball a R, (-u x).toENNReal ∂μ ≤
        μ (ball (0 : E) R) * ENNReal.ofReal H := by
  have hbot : u a ≠ ⊥ :=
    ne_bot_of_gt ((EReal.bot_lt_coe (-H)).trans_le (by simpa using hcenter))
  have hactual := hu.ae_finite_and_integrableOn_ball μ a hR hBU hbot
  exact ⟨hactual.2.1, hactual.1,
    localL1_of_center_lower_bound hu μ a R H
      (ball_subset_closedBall.trans hBU) hzero hcenter⟩

/-- The same quantitative estimate after a complex affine coordinate map.
For a rescaled ball, take L to be the appropriate scalar multiple of id.
The integral is in the new coordinates; no unproved Jacobian is asserted. -/
theorem localL1_affine_coordinates
    {u : E → EReal} {U : Set E} (hu : DiscPshOn u U)
    (μ : Measure E) [μ.IsAddHaarMeasure] (L : E →L[ℂ] E) (b : E) (R H : ℝ)
    (hBU : ball (0 : E) R ⊆ (fun y => b + L y) ⁻¹' U)
    (hzero : ∀ y ∈ ball (0 : E) R, u (b + L y) ≤ 0)
    (hcenter : -(H : EReal) ≤ u b) :
    ∫⁻ y in ball (0 : E) R, (-u (b + L y)).toENNReal ∂μ ≤
      μ (ball (0 : E) R) * ENNReal.ofReal H := by
  exact localL1_of_center_lower_bound (hu.comp_affine L b) μ 0 R H
    hBU hzero (by simpa using hcenter)

end UniformSkoda
