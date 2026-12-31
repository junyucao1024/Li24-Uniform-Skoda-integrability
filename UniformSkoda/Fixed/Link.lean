module

public import UniformSkoda.Fixed.Tian
public import UniformSkoda.Kolodziej.Connected
import Mathlib.Tactic

/-!
# The full hypothesis (1) in Li 3.1

The local line tests contain the smooth strictly positive tests.
In particular, connectedness in the fixed-manifold assertion is
necessary if one uses only one global supremum for normalization.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

universe u

section

variable {M : Type u} [TopologicalSpace M] {n : ℕ} [ChartedSpace (Space n) M]
  [IsManifold 𝓘(ℂ, Space n) ω M] {U : M → Set M} {p : M → M → ℝ}
  [MeasurableSpace M] {μ : Measure M} {α A : ℝ}

theorem smooth_bound (h : LocalKahler n U p)
    (hi : ∀ u, Psh n U p u → (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal A)
    {ψ : M → ℝ} (hz : IsGreatest (range ψ) 0)
    (hp : ∀ x, PositiveIn (chartAt (Space n) x) (U x) (ψ + p x)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-α * ψ x)) ∂μ) ≤ ENNReal.ofReal A := by
  simpa only [Skoda.exponentialWeight_coe] using hi _ (Psh.of_smooth h hz hp)

variable [BorelSpace M] [T2Space M] [CompactSpace M]

/-- Theorem 1.1 with a single supremum characterizes connectedness
among nonempty compact Kähler manifolds. -/
theorem connected_iff [Nonempty M] (Ω : KahlerForm n M) (hx : ∀ x, x ∈ U x)
    (h : ∀ x, LocalMetric Ω x (U x) (p x)) :
    ConnectedSpace M ↔ ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ u, Psh n U p u →
      (∫⁻ x, Skoda.exponentialWeight α (u x) ∂((n.factorial : ℝ≥0∞) • Ω.volume)) ≤
        ENNReal.ofReal A := by
  constructor
  · intro hc
    exact Original.theorem_1_1 Ω hx h
  rintro ⟨α, A, hα, hA, hi⟩
  let ν := (n.factorial : ℝ≥0∞) • Ω.volume
  have : ν.IsOpenPosMeasure := Measure.isOpenPosMeasure_smul Ω.volume
    (by exact_mod_cast (Nat.factorial_pos n).ne')
  have : IsFiniteMeasure ν := by
    constructor
    simp only [ν, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)
  have hb : Kolodziej.SkodaBound Ω ν α A := fun ψ hψ hz =>
    smooth_bound (.of_metric hx h) hi hz (fun x => ((h x).perturb hψ).positive)
  exact hb.connected hα hA

end

/-- Li, Theorem 3.1 with (1) imposed on the full singular class. -/
theorem theorem_3_1_psh (n : ℕ) {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Space n) M]
      [IsManifold 𝓘(ℂ, Space n) ω M] [MeasurableSpace M] [BorelSpace M]
      [T2Space M] [CompactSpace M] (U : M → Set M) (p : M → M → ℝ), LocalKahler n U p →
      ∀ (μ : Measure M), IsProbabilityMeasure μ →
      (∀ u, Psh n U p u → (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal A) →
      ∀ φ : M → ℝ, sSup (range φ) = 0 →
        (∀ x, PositiveIn (chartAt (Space n) x) (U x) (φ + p x)) →
        (∃ V : ℝ≥0∞, ∀ x, EquationIn (chartAt (Space n) x) (U x) (φ + p x) (V • μ)) →
        Continuous φ ∧ (∀ x, |φ x| ≤ C) ∧ ∀ ν : Measure M, eLpNorm φ ⊤ ν ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hb⟩ := theorem_3_1.{u} n hα hA
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ U p h μ hμ hi φ hz hp he
  have := nonempty_of_isProbabilityMeasure μ
  have hc := h.continuous_of_positive hp
  have hm := (isCompact_range hc).isGreatest_sSup (range_nonempty φ)
  rw [hz] at hm
  exact hb U p h μ hμ (fun _ => smooth_bound h hi) φ hm hp he

end UniformSkoda.MongeAmpere
