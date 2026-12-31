module

public import UniformSkoda.Skoda.Statement
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Passing exponential bounds to singular limits

This is the Fatou step of a regularization proof. The analytic bound for
the approximating functions remains an explicit hypothesis; this module
does not claim the classical Skoda estimate itself.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Skoda

theorem continuous_exponentialWeight (α : ℝ) : Continuous (exponentialWeight α) := by
  apply ENNReal.continuous_exp.comp
  apply continuous_iff_continuousAt.mpr
  intro t
  exact EReal.Tendsto.const_mul tendsto_id
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))

/-- A uniform exponential bound survives almost-everywhere convergence of
extended-real potentials. No finiteness of the limit at every point is needed. -/
theorem exponential_bound_of_ae_tendsto
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (α : ℝ) {u : X → EReal} {uSeq : ℕ → X → EReal} {C : ℝ≥0∞}
    (hSeq : ∀ j, AEMeasurable (fun x => exponentialWeight α (uSeq j x)) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => uSeq j x) atTop (𝓝 (u x)))
    (hbound : ∀ j, ∫⁻ x, exponentialWeight α (uSeq j x) ∂μ ≤ C) :
    ∫⁻ x, exponentialWeight α (u x) ∂μ ≤ C := by
  have hexplim : ∀ᵐ x ∂μ,
      Tendsto (fun j => exponentialWeight α (uSeq j x)) atTop
        (𝓝 (exponentialWeight α (u x))) :=
    hlim.mono fun x hx => (continuous_exponentialWeight α).continuousAt.tendsto.comp hx
  calc
    _ = ∫⁻ x, liminf (fun j => exponentialWeight α (uSeq j x)) atTop ∂μ :=
      lintegral_congr_ae (hexplim.mono fun _ hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun j => ∫⁻ x, exponentialWeight α (uSeq j x) ∂μ) atTop :=
      lintegral_liminf_le' hSeq
    _ ≤ C := by
      exact liminf_le_of_frequently_le (Filter.Eventually.of_forall hbound).frequently

end Skoda
