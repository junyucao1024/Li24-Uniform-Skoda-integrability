module

public import UniformSkoda.ScaleAverage
public import UniformSkoda.Snc.FibreClass
public import UniformSkoda.Kahler.LocalPsh

/-!
# Direct propagation on the original SNC family

Project the two bounds from the original uniform dyadic estimate. Here
one needs only the local potential tests. The direct fibrewise Theorem
2.9 with this weaker hypothesis is already named `Intrinsic.theorem_2_9`.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Snc

open Metric MeasureTheory
open scoped ENNReal

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {ρ : ℝ}

theorem lemma_2_6_direct (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 4)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ S.model.atlas) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ c ∈ s, ∀ u, S.Normalized t u → ∀ w ∈ c.coreDomain, c.map w ∈ S.fibre t →
        0 < logMeasure c.p c.q (dyadicScale w ρ) ∧ logMeasure c.p c.q (dyadicScale w ρ) < ⊤ ∧
          (∫⁻ z in dyadicScale w ρ, (u (c.scalePoint t z)).abs ∂logMeasure c.p c.q) ≤
            ENNReal.ofReal C * logMeasure c.p c.q (dyadicScale w ρ) := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := Model.uniform_dyadic_average hρ hρ' s hs
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro t ht ht' c hc u hu w hw hf
  have ha := h t ht ht' c hc u (hu.model (norm_pos_iff.mp ht)) w hw hf
  exact ⟨ha.1, ha.2.1, ha.2.2.1⟩

theorem corollary_2_8_direct (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 4)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ S.model.atlas) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ c ∈ s, ∀ u, S.Normalized t u → ∀ w ∈ c.coreDomain, c.map w ∈ S.fibre t →
        0 < logMeasure c.p c.q (dyadicScale w ρ) ∧ logMeasure c.p c.q (dyadicScale w ρ) < ⊤ ∧
          (∫⁻ z in dyadicScale w ρ, Skoda.exponentialWeight α (u (c.scalePoint t z))
              ∂logMeasure c.p c.q) ≤ ENNReal.ofReal C * logMeasure c.p c.q (dyadicScale w ρ) := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := Model.uniform_dyadic_average hρ hρ' s hs
  refine ⟨δ, α, C, hδ, hα, hC, ?_⟩
  intro t ht ht' c hc u hu w hw hf
  have ha := h t ht ht' c hc u (hu.model (norm_pos_iff.mp ht)) w hw hf
  exact ⟨ha.1, ha.2.1, ha.2.2.2⟩

end UniformSkoda.Snc

namespace UniformSkoda.Original

open Snc MeasureTheory
open scoped ENNReal

/-- Direct proof of the precise statement of Theorem 2.9. The stronger
intrinsic theorem does not require the ambient metric. -/
theorem theorem_2_9_direct {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} (S : Family E X I (n + 1)) (_h : S.KahlerPotentials) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : Finset I → ℝ) (s : Finset S.Polydisc),
      (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧ (∀ P ∈ s, P.Framed) ∧
      (∀ J ∈ S.strata, S.region ρ J ⊆ ⋃ P ∈ s, ⋃ (_ : P.labels = J), P.piece ρ) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ) ∧
      ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → (∃ i, a i = 0) → ∀ μ : ∀ t : ℂ, Measure (S.fibre t),
        S.ClassBound ρ s a μ →
        ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
          μ t univ ≤ ENNReal.ofReal A ∧
          ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
            (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A :=
  Intrinsic.theorem_2_9 S hε

end UniformSkoda.Original
