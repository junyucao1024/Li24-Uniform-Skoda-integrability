module

public import UniformSkoda.Examples.ConicEstimate
public import UniformSkoda.Examples.ConicPole
public import UniformSkoda.Examples.ConicSubmersion
public import UniformSkoda.Tails

/-!
# A logarithmic pole in the support of the chart probability

Placing a pole at an arbitrary point shows that the probability
vanishes on every singleton. Regularity then rules out all atoms.
Taking a support point for the pole gives a potential with finite
exponential integral and positive mass at arbitrarily negative
finite levels. This tests the estimate where the potential is singular.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Conic

variable {μ : Measure X} {t : ℂ} {α C : ℝ} {u : X → EReal}

/-- All poles of a potential with integrable exponential have measure zero. -/
theorem pole_null (hμ : μ (S.fibre t)ᶜ = 0) (hα : 0 < α) (hu : S.Normalized t u)
    (hi : (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C) :
    μ {x | u x = ⊥} = 0 :=
  Tails.pole_null (S.continuous.measurable (measurableSet_singleton _)) hμ hα hu.1 hi

/-- An exponential bound for all normalized potentials excludes all atoms
because any one point can be prescribed as a pole. -/
theorem noAtoms_of_estimate [IsFiniteMeasure μ] (ht : 0 < logLength t)
    (hμ : μ (S.fibre t)ᶜ = 0) (hα : 0 < α)
    (h : ∀ v, S.Normalized t v →
      (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (v x) ∂μ) ≤ ENNReal.ofReal C) :
    NoAtoms μ := by
  have hsingle (x : X) : μ {x} = 0 := by
    obtain ⟨v, hv, hx⟩ := exists_pole_at ht x
    exact measure_mono_null (singleton_subset_iff.mpr hx) (pole_null hμ hα hv (h _ hv))
  exact Tails.noAtoms hsingle

/-- Arbitrarily deep finite sublevels have positive measure when a pole
lies in the support of the probability. -/
theorem finite_sublevel_pos (hμ : μ (S.fibre t)ᶜ = 0) (hu : S.Normalized t u)
    (hn : μ {x | u x = ⊥} = 0) {x : X} (hx : x ∈ μ.support) (hp : u x = ⊥) (B : ℝ) :
    0 < μ {y | y ∈ S.fibre t ∧ ⊥ < u y ∧ u y < (B : EReal)} :=
  Tails.finite_sublevel_pos (isClosed_singleton.preimage S.continuous) hμ hu.1 hn hx hp B

/-- The conic probabilities have no atoms. A normalized potential with a
pole in their support still satisfies the uniform exponential bound, and
even after removing all poles its arbitrarily deep sublevels are seen by
the measure. -/
theorem node_support_estimate :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      let μ := nodeChart.patchProbability t
      IsProbabilityMeasure μ ∧ μ (S.fibre t)ᶜ = 0 ∧ NoAtoms μ ∧
      ∃ u : X → EReal, S.Normalized t u ∧
        (∃ x ∈ S.fibre t ∩ μ.support, u x = ⊥) ∧
        μ {x | u x = ⊥} = 0 ∧
        (∀ B : ℝ, 0 < μ {x | x ∈ S.fibre t ∧ ⊥ < u x ∧ u x < (B : EReal)}) ∧
        (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := node_probability_estimate
  refine ⟨min δ 1, α, C, lt_min hδ one_pos, hα, hC, ?_⟩
  intro t ht ht' μ
  obtain ⟨hd, h1⟩ := lt_min_iff.mp ht'
  obtain ⟨hprob, hnull, hb⟩ := h t ht hd
  have hL : 0 < logLength t := neg_pos.mpr (Real.log_neg ht h1)
  have hs : IsClosed (S.fibre t) := isClosed_singleton.preimage S.continuous
  obtain ⟨x, hx⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hf : x ∈ S.fibre t := Measure.support_subset_of_isClosed hs hnull hx
  obtain ⟨v, hv, hp⟩ := exists_pole_at hL x
  have hn := pole_null hnull hα hv (hb _ hv)
  exact ⟨hprob, hnull, noAtoms_of_estimate hL hnull hα hb, v, hv, ⟨x, ⟨hf, hx⟩, hp⟩, hn,
    finite_sublevel_pos hnull hv hn hx hp, hb _ hv⟩

/-- The same exponent controls the distribution of finite values. -/
theorem finite_sublevel_le (hα : 0 < α) (hu : S.Normalized t u)
    (hi : (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C)
    (B : ℝ) :
    μ {x | x ∈ S.fibre t ∧ ⊥ < u x ∧ u x < ((-B : ℝ) : EReal)} ≤
      ENNReal.ofReal (C * Real.exp (-(α * B))) :=
  Tails.finite_sublevel_le (S.continuous.measurable (measurableSet_singleton _)) hα hu.1 hi B

/-- A potential whose finite tails are all nonempty in measure and
decay at a uniform exponential rate. -/
theorem node_tail_estimate :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      let μ := nodeChart.patchProbability t
      IsProbabilityMeasure μ ∧ NoAtoms μ ∧
      ∃ u : X → EReal, S.Normalized t u ∧
        (∃ x ∈ S.fibre t ∩ μ.support, u x = ⊥) ∧
        ∀ B : ℝ, let A := {x | x ∈ S.fibre t ∧ ⊥ < u x ∧ u x < ((-B : ℝ) : EReal)}
        0 < μ A ∧ μ A ≤ ENNReal.ofReal (C * Real.exp (-(α * B))) := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := node_support_estimate
  refine ⟨δ, α, C, hδ, hα, hC, ?_⟩
  intro t ht ht'
  obtain ⟨hprob, _, hn, v, hv, hp, _, hpos, hi⟩ := h t ht ht'
  exact ⟨hprob, hn, v, hv, hp, fun B => ⟨hpos (-B), finite_sublevel_le hα hv hi B⟩⟩

end UniformSkoda.Examples.Conic
