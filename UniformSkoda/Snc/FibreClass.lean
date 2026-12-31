module

public import UniformSkoda.Snc.FibreMeasure
public import UniformSkoda.Snc.FibreByParts
public import UniformSkoda.Snc.ClassMeasureMass

/-!
# Li §2.6 on the given fibres

The local upper bound (4) is an inequality of measures on the fibre.
It bounds total mass even in the absence of normalized potentials.
Both proofs of the exponential estimate use the same local hypothesis.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace UniformSkoda
open Snc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    {d : ℕ}

namespace Snc.Family

variable (S : Family E X I d)

/-- Inequality (4) on the indicated pieces of the nearby fibres.
Each chart has a fixed upper constant as the parameter varies. -/
@[expose] def ClassBound (ρ : Finset I → ℝ) (s : Finset S.Polydisc) (a : I → ℝ)
    (μ : ∀ t : ℂ, Measure (S.fibre t)) : Prop :=
  ∀ P ∈ s, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
    (μ t).restrict (Subtype.val ⁻¹' P.piece ρ) ≤
      ENNReal.ofReal (C / logLength t ^ S.exponent a) • P.comparison ρ a t

variable {S} {ρ : Finset I → ℝ} {s : Finset S.Polydisc} {a : I → ℝ}
    {μ : ∀ t : ℂ, Measure (S.fibre t)}

theorem classBound_iff :
    S.ClassBound ρ s a μ ↔
      ∀ P ∈ s, P.StratumBound ρ a (fun t => (μ t).map Subtype.val) := by
  simp only [ClassBound, Polydisc.stratumBound_iff_fibre_measure]

theorem ClassBound.mass (h : S.ClassBound ρ s a μ) (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      μ t univ ≤ ENNReal.ofReal C :=
  mass_bound_on_fibres S ρ a ha s μ hc (classBound_iff.mp h)

theorem ClassBound.with_mass (h : S.ClassBound ρ s a μ) (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ)
    (hu : ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
        (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A) :
    ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      μ t univ ≤ ENNReal.ofReal A ∧
      ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
        (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  obtain ⟨δ, α, A, hδ, hα, hA, hu⟩ := hu
  obtain ⟨ε, B, hε, _, hb⟩ := h.mass ha hc
  refine ⟨min δ ε, α, max A B, lt_min hδ hε, hα, hA.trans_le (le_max_left _ _), ?_⟩
  intro t ht ht'
  obtain ⟨htδ, htε⟩ := lt_min_iff.mp ht'
  exact ⟨(hb t ht htε).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)),
    fun u hv => (hu t ht htδ u hv).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩

end Snc.Family

namespace Intrinsic

/-- Theorem 2.9 and the normalization assertion following (4).
Choose the chart pieces first. For any admissible weights and measures
there is one triple of constants for all small nonzero parameters and
all normalized singular potentials on the corresponding fibres. -/
theorem theorem_2_9 (S : Family E X I d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : Finset I → ℝ) (s : Finset S.Polydisc),
      (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧ (∀ P ∈ s, P.Framed) ∧
      (∀ J ∈ S.strata, S.region ρ J ⊆ ⋃ P ∈ s, ⋃ (_ : P.labels = J), P.piece ρ) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ) ∧
      ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → (∃ i, a i = 0) → ∀ μ : ∀ t : ℂ, Measure (S.fibre t),
        S.ClassBound ρ s a μ →
        ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
          μ t univ ≤ ENNReal.ofReal A ∧
          ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
            (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  obtain ⟨ρ, s, hρ, hs, hr, hc, h⟩ := theorem_2_9_on_fibres S hε
  refine ⟨ρ, s, hρ, hs, hr, hc, ?_⟩
  intro a ha hz μ hμ
  exact hμ.with_mass ha hc (h a ha hz μ (Family.classBound_iff.mp hμ))

/-- The same conclusion by the test functions and integration by parts
of §§2.1–2.3 for a fixed positive metric with smooth local potentials. -/
theorem theorem_2_9_by_parts {n : ℕ} {S : Family E X I (n + 1)}
    {G : S.AmbientMetric} (hg : G.HasPotentials) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : Finset I → ℝ) (s : Finset S.Polydisc),
      (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧ (∀ P ∈ s, P.Framed) ∧
      (∀ J ∈ S.strata, S.region ρ J ⊆ ⋃ P ∈ s, ⋃ (_ : P.labels = J), P.piece ρ) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ) ∧
      ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → (∃ i, a i = 0) → ∀ μ : ∀ t : ℂ, Measure (S.fibre t),
        S.ClassBound ρ s a μ →
        ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
          μ t univ ≤ ENNReal.ofReal A ∧
          ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
            (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  obtain ⟨ρ, s, hρ, hs, hr, hc, h⟩ := theorem_2_9_on_fibres_by_parts hg hε
  refine ⟨ρ, s, hρ, hs, hr, hc, ?_⟩
  intro a ha hz μ hμ
  exact hμ.with_mass ha hc (h a ha hz μ (Family.classBound_iff.mp hμ))

end Intrinsic
end UniformSkoda
