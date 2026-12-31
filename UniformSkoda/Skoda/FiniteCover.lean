module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Tactic

/-! # Uniform integral bounds from a fixed finite ball cover

Compactness chooses the finite cover before the measure, function, or local
bound. No measurability assumption on the nonnegative function is needed:
the unrestricted nonnegative integral is subadditive over unions of domains.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Skoda

theorem lintegral_finset_biUnion_le
    {X I : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Finset I) (A : I → Set X) (f : X → ℝ≥0∞) :
    (∫⁻ x in ⋃ i ∈ s, A i, f x ∂μ) ≤
      ∑ i ∈ s, ∫⁻ x in A i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
      simpa [his] using
        (lintegral_union_le f (A i) (⋃ j ∈ s, A j)).trans
          (add_le_add le_rfl ih)

/-- One positive finite constant controls the integral over a fixed compact
set from uniform bounds on balls centered in that set. -/
theorem exists_compact_ball_lintegral_bound
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (S : Set E) (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ≥0∞, 0 < D ∧ D < ⊤ ∧
      ∀ (μ : Measure E) (f : E → ℝ≥0∞) (K : ℝ≥0∞),
        (∀ b ∈ S, (∫⁻ x in ball b δ, f x ∂μ) ≤ K) →
          (∫⁻ x in S, f x ∂μ) ≤ D * K := by
  classical
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover
    (fun b : S => ball (b : E) δ) (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hδ⟩)
  refine ⟨(s.card : ℝ≥0∞) + 1, by positivity, by finiteness, ?_⟩
  intro μ f K hK
  calc
    (∫⁻ x in S, f x ∂μ) ≤ ∫⁻ x in ⋃ b ∈ s, ball (b : E) δ, f x ∂μ :=
      lintegral_mono_set hs
    _ ≤ ∑ b ∈ s, ∫⁻ x in ball (b : E) δ, f x ∂μ :=
      lintegral_finset_biUnion_le μ s _ f
    _ ≤ ∑ _b ∈ s, K := Finset.sum_le_sum (fun b _ => hK b b.property)
    _ = (s.card : ℝ≥0∞) * K := by simp
    _ ≤ ((s.card : ℝ≥0∞) + 1) * K := by
      rw [add_mul, one_mul]
      exact le_add_of_nonneg_right (by positivity)

/-- In a proper metric space, uniformly controlled small balls cover the unit
ball with a positive finite factor chosen independently of the integrand. -/
theorem exists_unitBall_lintegral_cover_bound
    {E : Type*} [PseudoMetricSpace E] [ProperSpace E] [MeasurableSpace E]
    (c : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ≥0∞, 0 < D ∧ D < ⊤ ∧
      ∀ (μ : Measure E) (f : E → ℝ≥0∞) (K : ℝ≥0∞),
        (∀ b ∈ closedBall c 1, (∫⁻ x in ball b δ, f x ∂μ) ≤ K) →
          (∫⁻ x in ball c 1, f x ∂μ) ≤ D * K := by
  obtain ⟨D, hDpos, hDfin, hbound⟩ :=
    exists_compact_ball_lintegral_bound (closedBall c 1) (isCompact_closedBall c 1) hδ
  refine ⟨D, hDpos, hDfin, ?_⟩
  intro μ f K hK
  exact (lintegral_mono_set ball_subset_closedBall).trans (hbound μ f K hK)

end Skoda
