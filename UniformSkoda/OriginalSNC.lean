module

public import UniformSkoda.Integration.Exponent
public import UniformSkoda.Kahler.LocalPsh
public import UniformSkoda.Snc.ClassProbability

/-!
# Li's Theorem 2.9 by integration by parts

The semistable theorem is independent of the construction of a model
from the algebraic input. It can therefore be applied to that model in
the proof of Theorem 1.3 without any circular imports.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace UniformSkoda.Original

open Snc

/-- Theorem 2.9 in local form. Choose one positive exponent for the
given family and metric, before the weights or measures. The condition
on the measures is local in any adapted chart and involves no auxiliary
atlas. Every sufficiently small nonzero fibre admits the zero potential. -/
theorem theorem_2_9_local {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} (S : Family E X I (n + 1)) (h : S.KahlerPotentials) :
    ∃ α : ℝ, 0 < α ∧ ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → (∃ i, a i = 0) →
      ∀ μ : ∀ t : ℂ, Measure (S.fibre t), S.LocalClassBound a μ →
        ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
          S.FibreNormalized t (fun _ => 0) ∧ μ t univ ≤ ENNReal.ofReal A ∧
          ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
          ∀ β ≤ α, (∫⁻ x, Skoda.exponentialWeight β (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  obtain ⟨α, hα, hbound⟩ := h.hasPotentials.exponent_local
  refine ⟨α, hα, ?_⟩
  intro a ha hz μ hμ
  obtain ⟨A, hA, he⟩ := hbound a ha μ hμ
  have hzero := h.eventually_fibreNormalized_zero ⟨hz.choose⟩
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp (hzero.and he)
  exact ⟨δ, A, hδ, hA, fun _ ht hsmall =>
    hd ⟨mem_ball_zero_iff.mpr hsmall, norm_pos_iff.mp ht⟩⟩

/-- Non-vacuity and a probability formulation of Theorem 2.9.
For every set of orders one full-support probability characterizes the
class in (4). The same exponent works for all orders, and for each
order the bound applies to any dominated measure on an individual
fibre, with linear dependence on the domination constant. -/
theorem theorem_2_9_reference {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} (S : Family E X I (n + 1)) (h : S.KahlerPotentials) :
    ∃ α : ℝ, 0 < α ∧ ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → (∃ i, a i = 0) →
      ∃ ν : ∀ t : ℂ, Measure (S.fibre t), S.LocalClassBound a ν ∧
        (∀ μ : ∀ t : ℂ, Measure (S.fibre t), S.LocalClassBound a μ ↔
          ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), μ t ≤ ENNReal.ofReal D • ν t) ∧
        ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
          IsProbabilityMeasure (ν t) ∧ (ν t).IsOpenPosMeasure ∧
          S.FibreNormalized t (fun _ => 0) ∧
          (∀ u : S.fibre t → EReal, S.FibreNormalized t u ↔
            sSup (range u) = 0 ∧ S.FibreLocalPsh t u) ∧
          ∀ D : ℝ, 0 < D → ∀ μ : Measure (S.fibre t), μ ≤ ENNReal.ofReal D • ν t →
          ∀ u : S.fibre t → EReal, sSup (range u) = 0 → S.FibreLocalPsh t u →
          ∀ β ≤ α, (∫⁻ x, Skoda.exponentialWeight β (u x) ∂μ) ≤ ENNReal.ofReal (D * A) := by
  obtain ⟨α, hα, he⟩ := theorem_2_9_local S h
  refine ⟨α, hα, ?_⟩
  intro a ha hz
  obtain ⟨ν, hν, hprob, hclass⟩ := S.exists_reference_probability ha hz
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp
    (hprob.and h.eventually_fibreNormalized_iff_localPsh)
  obtain ⟨δ, A, hδ, hA, hbound⟩ := he a ha hz ν hν
  refine ⟨ν, hν, hclass, min r δ, A, lt_min hr hδ, hA, ?_⟩
  intro t ht hmin
  obtain ⟨htr, htδ⟩ := lt_min_iff.mp hmin
  obtain ⟨⟨hp, hs⟩, hiff⟩ := hr' (a := t) ⟨mem_ball_zero_iff.mpr htr, norm_pos_iff.mp ht⟩
  obtain ⟨hzero, _, hb⟩ := hbound t ht htδ
  refine ⟨hp, hs, hzero, hiff, ?_⟩
  intro D hD μ hμ u hsup hpsh β hβ
  have hu := (hiff u).mpr ⟨hsup, hpsh⟩
  refine (lintegral_mono' hμ le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul hD.le]
  exact mul_le_mul_right (hb u hu β hβ) _

/-- Theorem 2.9 on a prescribed stratum cover. Choose the exponent
and the bound before specifying the parameter, the local constant in
(4), the measure on that single fibre, or the potential. The bound
is linear in the local comparison constant. -/
theorem theorem_2_9_uniform {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} {S : Family E X I (n + 1)} (h : S.KahlerPotentials)
    {ρ : Finset I → ℝ} {s : Finset S.Polydisc}
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) :
    ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ C : ℝ, 0 < C → ∀ μ : Measure (S.fibre t), S.ClassAt ρ s a t C μ →
        μ univ ≤ ENNReal.ofReal (C * A) ∧
        ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
          (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal (C * A) := by
  have hb : S.ClassBound ρ s a (S.classMajorant ρ s a) := Family.classBound_majorant
  obtain ⟨α, hα, he⟩ := theorem_2_9_local S h
  obtain ⟨δ, A, hδ, hA, hm⟩ := he a ha hz _ (hb.local hcov)
  refine ⟨δ, α, A, hδ, hα, hA, ?_⟩
  intro t ht hδt C hC μ hμ
  obtain ⟨_, hmass, hbound⟩ := hm t ht hδt
  have hle := hμ.le_smul_majorant hC
  rw [ENNReal.ofReal_mul hC.le]
  constructor
  · refine (Measure.le_iff.mp hle univ MeasurableSet.univ).trans ?_
    rw [smul_apply, smul_eq_mul]
    exact mul_le_mul_right hmass _
  · intro u hu
    refine (lintegral_mono' hle le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    exact mul_le_mul_right (hbound u hu α le_rfl) _

/-- Li, Theorem 2.9. Choose tube radii and adapted polydiscs before the
weights and measures. Inequality (4) bounds total mass and the exponential
integral on the original fibres, uniformly in the punctured parameter. -/
theorem theorem_2_9 {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} (S : Family E X I (n + 1)) (h : S.KahlerPotentials) {ε : ℝ} (hε : 0 < ε) :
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
  obtain ⟨ρ, hρ, hle⟩ := S.exists_adapted_radii hε
  obtain ⟨s, hs, hreg, hcov⟩ := hρ.exists_finite
  refine ⟨ρ, s, fun J => ⟨hρ.1 J, hle J⟩, hs, hreg, hcov, ?_⟩
  intro a ha hz
  obtain ⟨δ, α, A, hδ, hα, hA, hbound⟩ := theorem_2_9_uniform h hcov ha hz
  intro μ hμ
  obtain ⟨C, hC, hsmall⟩ := Family.classBound_iff_eventually.mp hμ
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp hsmall
  refine ⟨min δ r, α, C * A, lt_min hδ hr, hα, mul_pos hC hA, ?_⟩
  intro t ht hmin
  obtain ⟨htδ, htr⟩ := lt_min_iff.mp hmin
  exact hbound t ht htδ C hC (μ t) (hr' ⟨mem_ball_zero_iff.mpr htr, norm_pos_iff.mp ht⟩)

end UniformSkoda.Original
