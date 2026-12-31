module

public import UniformSkoda.Skoda.Classical

/-!
# Downstream uses of the classical local Skoda theorem

These examples check the public interface without reproducing the proof.
The real-valued corollary displays the usual absolute value and exponential
while retaining the nonnegative Lebesgue integral in the statement.
-/

public section
noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace Skoda

example (n : ℕ) : ClassicalLocalSkoda n := classicalLocalSkoda n

/-- The theorem also covers the zero-dimensional complex Euclidean space. -/
theorem classicalLocalSkoda_dim_zero : ClassicalLocalSkoda 0 :=
  classicalLocalSkoda 0

/-- The one-dimensional instance has no additional regularity assumptions. -/
theorem classicalLocalSkoda_dim_one : ClassicalLocalSkoda 1 :=
  classicalLocalSkoda 1

/-- Familiar real-valued form of the uniform exponential estimate. The
constants still precede the potential, and depend only on the dimension. -/
theorem classicalLocalSkoda_real (n : ℕ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ u : ComplexEuclidean n → ℝ,
        PshLines.PlurisubharmonicOn (fun z => (u z : EReal)) (ball 0 2) →
        (∫⁻ z in ball 0 2, ENNReal.ofReal |u z|) ≤ 1 →
        (∫⁻ z in ball 0 1, ENNReal.ofReal (Real.exp (-α * u z))) ≤
          ENNReal.ofReal C := by
  obtain ⟨α, C, hα, hC, hbound⟩ := classicalLocalSkoda n
  refine ⟨α, C, hα, hC, ?_⟩
  intro u hu hnorm
  have htrue : (∫⁻ z in ball 0 2, ((u z : EReal)).abs) ≤ 1 := by
    simpa only [EReal.abs_def] using hnorm
  simpa only [exponentialWeight_coe] using hbound (fun z => (u z : EReal)) hu htrue

end Skoda
