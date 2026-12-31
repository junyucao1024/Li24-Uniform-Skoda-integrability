module

public import UniformSkoda.Fixed.Potential
public import UniformSkoda.Fixed.Chart

/-!
# Tian's estimate in Li, Theorem 1.1

The proof works with any continuous chart density of full support.
It specializes to the unnormalized top power of a Kähler metric on
a compact connected manifold. An input specified by local Kähler
potentials supplies both the metric and its measure.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder

namespace UniformSkoda

universe u

open MongeAmpere

variable {M : Type u} [TopologicalSpace M]

section

variable {n : ℕ} [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
  {U : M → Set M} {p : M → M → ℝ} [T2Space M] [CompactSpace M]

local notation "χ" => chartAt (Space n)

theorem MongeAmpere.LocalKahler.of_metric {Ω : KahlerForm n M}
    (hx : ∀ x, x ∈ U x) (h : ∀ x, LocalMetric Ω x (U x) (p x)) :
    LocalKahler n U p := by
  intro x
  refine ⟨(h x).isOpen, hx x, (h x).subset, (h x).positive, ?_⟩
  intro y hy
  have hd := (smoothAt_iff.mp ((h x).smooth y hy)).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  have hd' := (smoothAt_iff.mp ((h y).smooth y (hx y))).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  rw [hessian_eq hd, hessian_eq hd']
  exact congrArg ContinuousAlternatingMap.coeffMatrix
    (((h x).eq _ hy).symm.trans ((h y).eq _ (hx y)))

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

omit [IsManifold 𝓘(ℂ, Space n) ω M] [T2Space M] in
theorem Fixed.of_density (h : LocalKahler n U p) (μ : Measure M)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {ρ : M → Space n → ℝ}
    (hm : ∀ x, InChart (χ x) μ (ρ x)) (hc : ∀ x, ContinuousOn (ρ x) (χ x).target) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ u, Psh n U p u →
      (∫⁻ y, Skoda.exponentialWeight α (u y) ∂μ) ≤ ENNReal.ofReal A := by
  let F := {u | Psh n U p u}
  have hs : Step F μ := by
    apply Step.of_charts (F := F) n (fun _ hu => ⟨hu.1, Psh.nonpos hu⟩)
    intro x
    have hi := (h x).2.2.1
    exact ⟨χ x, χ x '' U x, ρ x, p x ∘ (χ x).symm, mem_chart_source _ _,
      mem_image_of_mem _ (h x).2.1, (χ x).isOpen_image_of_subset_source (h x).1 hi,
      ((χ x).mapsTo.mono_left hi).image_subset, hm x, hc x, (h x).2.2.2.1.continuousOn,
      fun _ hu => Psh.local_psh hu h x⟩
  exact hs.global fun _ hu => hu.2.1

/-- A fixed Kähler manifold with its actual local potentials. The result
uses the full volume and all normalized ω-psh tests. -/
theorem Original.theorem_1_1 (Ω : KahlerForm n M) (hx : ∀ x, x ∈ U x)
    (h : ∀ x, LocalMetric Ω x (U x) (p x)) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ u, Psh n U p u →
      (∫⁻ x, Skoda.exponentialWeight α (u x) ∂((n.factorial : ℝ≥0∞) • Ω.volume)) ≤
        ENNReal.ofReal A := by
  obtain ⟨α, A, hα, hA, hb⟩ := Fixed.of_density (.of_metric hx h) Ω.volume
    (volume_inChart Ω) (fun x => (volume_smooth Ω x).continuousOn)
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  refine ⟨α, (n.factorial : ℝ) * A, hα, mul_pos hf hA, ?_⟩
  intro u hu
  rw [lintegral_smul_measure, ENNReal.ofReal_mul hf.le, ENNReal.ofReal_natCast]
  exact mul_le_mul_right (hb u hu) _

end

namespace MongeAmpere
variable [MeasurableSpace M]

/-- Li, Theorem 1.1 (Tian). The unique volume ν has the convention
ω^n / n!, so the displayed measure in (1) is n! times ν. -/
theorem theorem_1_1 {n : ℕ} [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
    [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {U : M → Set M} {p : M → M → ℝ} (h : LocalKahler n U p) :
    ∃ ν : Measure M, IsFiniteMeasure ν ∧ ν.IsOpenPosMeasure ∧
      (∀ ρ, (∀ x, EquationIn (chartAt (Space n) x) (U x) (p x) ρ) ↔ ρ = ν) ∧
      ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ u, Psh n U p u →
        (∫⁻ x, Skoda.exponentialWeight α (u x) ∂((n.factorial : ℝ≥0∞) • ν)) ≤ ENNReal.ofReal A := by
  obtain ⟨Ω, hΩ⟩ := h.metric
  refine ⟨Ω.volume, inferInstance, inferInstance, ?_,
    Original.theorem_1_1 Ω (fun x => (h x).2.1) hΩ⟩
  intro ρ
  refine ⟨fun hρ => measure_eq_of_local ?_, fun he => he.symm ▸ fun x => (hΩ x).equation⟩
  intro x
  refine ⟨U x, (h x).1, (h x).2.1, restrict_eq_of_measurable (h x).1.measurableSet ?_⟩
  intro S hs hi
  exact (hρ x _ hs hi).trans ((hΩ x).equation _ hs hi).symm

end MongeAmpere
end UniformSkoda
