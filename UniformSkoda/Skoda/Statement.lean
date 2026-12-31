module

public import PshLines.PlurisubharmonicIntegrability
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Exact target of the classical local Skoda formalization

`ClassicalLocalSkoda` records the exact statement proved by
`Skoda.classicalLocalSkoda` in `UniformSkoda/Skoda/Classical.lean`.
The measure is the canonical Euclidean volume on `EuclideanSpace`.
Both the L1 norm and exponential weight retain the extended-real values at
poles. In particular, the exponential weight is infinite when `u = -∞`.
-/

public section

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace Skoda

abbrev ComplexEuclidean (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Extended nonnegative exponential weight; no `toReal` at poles. -/
@[expose] def exponentialWeight (α : ℝ) (t : EReal) : ℝ≥0∞ :=
  EReal.exp ((-α : ℝ) * t)

@[simp] theorem exponentialWeight_coe (α t : ℝ) :
    exponentialWeight α (t : EReal) = ENNReal.ofReal (Real.exp (-α * t)) := by
  change EReal.exp (((-α : ℝ) : EReal) * (t : EReal)) = _
  rw [← EReal.coe_mul, EReal.exp_coe]

@[simp] theorem exponentialWeight_bot {α : ℝ} (hα : 0 < α) :
    exponentialWeight α ⊥ = ∞ := by
  unfold exponentialWeight
  rw [EReal.coe_mul_bot_of_neg (neg_neg_of_pos hα), EReal.exp_top]

/-- The unrestricted classical theorem. Constants depend only
on the dimension and are quantified before the PSH potential. -/
@[expose] def ClassicalLocalSkoda (n : ℕ) : Prop :=
  ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
    ∀ u : ComplexEuclidean n → EReal,
      PshLines.PlurisubharmonicOn u (ball 0 2) →
      (∫⁻ z in ball 0 2, (u z).abs) ≤ 1 →
      (∫⁻ z in ball 0 1, exponentialWeight α (u z)) ≤ ENNReal.ofReal C

end Skoda
