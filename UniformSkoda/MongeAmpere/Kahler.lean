module

public import UniformSkoda.MongeAmpere.PotentialCover

/-!
# Li 3.1 with a Kähler metric specified by local potentials

The hypothesis about the metric and the two measure conditions use
only Mathlib concepts. Construct a global closed positive form from
the Hessian equalities before applying the analytic estimate.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

universe u

variable {M : Type u} [TopologicalSpace M]

/-- A Kähler metric from smooth strictly plurisubharmonic local
potentials whose complex Hessians agree on overlaps. -/
@[expose] def LocalKahler (n : ℕ) [ChartedSpace (Space n) M]
    (U : M → Set M) (p : M → M → ℝ) : Prop :=
  ∀ x, IsOpen (U x) ∧ x ∈ U x ∧ U x ⊆ (chartAt (Space n) x).source ∧
    PositiveIn (chartAt (Space n) x) (U x) (p x) ∧
    ∀ y ∈ U x, hessian (p x ∘ (chartAt (Space n) y).symm) (chartAt (Space n) y y) =
      hessian (p y ∘ (chartAt (Space n) y).symm) (chartAt (Space n) y y)

variable {n : ℕ} [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
  {U : M → Set M} {p : M → M → ℝ}

namespace LocalKahler
variable (h : LocalKahler n U p)

include h

theorem smooth (x : M) {y : M} (hy : y ∈ U x) :
    ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ (p x) y :=
  smooth_of_chart ((h x).2.2.1 hy) ((h x).2.2.2.1 _ hy).1

theorem agree (x : M) {y : M} (hy : y ∈ U x) :
    mddbar n (p y) y = mddbar n (p x) y := by
  have hf := (smoothAt_iff.mp (h.smooth x hy)).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  have hg := (smoothAt_iff.mp (h.smooth y (h y).2.1)).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  have he := (h x).2.2.2.2 y hy
  rw [hessian_eq hf, hessian_eq hg] at he
  exact (isOneOne_ddbar hg).ext (isOneOne_ddbar hf) he.symm

theorem metric [T2Space M] [CompactSpace M] :
    ∃ Ω : KahlerForm n M, ∀ x, LocalMetric Ω x (U x) (p x) := by
  let G : FormField (Space n) M 2 := fun x => mddbar n (p x) x
  have hp : G.IsPositive := by
    intro x
    obtain ⟨hd, he⟩ := (h x).2.2.2.1 _ (h x).2.1
    exact (at_center hd).mp he
  have hl : LocallyPotential G := by
    intro x
    have hx := (h x).1.eventually_mem (h x).2.1
    obtain ⟨f, hf, he⟩ := extend_smooth_germ (hx.mono fun _ hy => h.smooth x hy)
    refine ⟨f, hf, ?_⟩
    filter_upwards [hx, he.eventuallyEq_nhds] with y hy hy'
    exact (h.agree x hy).trans (mddbar_congr hy').symm
  exact ⟨{ toFormField := G, isPositive' := hp, isClosed' := hl.closed, isSmooth' := hl.smooth },
    fun x => ⟨(h x).1, (h x).2.2.1, fun _ => h.smooth x, fun _ => h.agree x⟩⟩

end LocalKahler

/-- Li, Theorem 3.1. A uniform bound for normalized smooth solutions
on arbitrary compact Kähler manifolds. It suffices to impose Skoda's
estimate on smooth tests with positive definite perturbed metric. -/
theorem theorem_3_1 (n : ℕ) {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Space n) M]
      [IsManifold 𝓘(ℂ, Space n) ω M] [MeasurableSpace M] [BorelSpace M]
      [T2Space M] [CompactSpace M] (U : M → Set M) (p : M → M → ℝ), LocalKahler n U p →
      ∀ (μ : Measure M), IsProbabilityMeasure μ →
      (∀ ψ : M → ℝ, IsGreatest (range ψ) 0 → (∀ x, PositiveIn (chartAt (Space n) x) (U x) (ψ + p x)) →
        (∫⁻ y, ENNReal.ofReal (Real.exp (-α * ψ y)) ∂μ) ≤ ENNReal.ofReal A) →
      ∀ φ : M → ℝ, IsGreatest (range φ) 0 →
        (∀ x, PositiveIn (chartAt (Space n) x) (U x) (φ + p x)) →
        (∃ V : ℝ≥0∞, ∀ x, EquationIn (chartAt (Space n) x) (U x) (φ + p x) (V • μ)) →
        Continuous φ ∧ (∀ x, |φ x| ≤ C) ∧ ∀ ν : Measure M, eLpNorm φ ⊤ ν ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hb⟩ := Original.theorem_3_1.{u} n hα hA
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ U p h μ hμ hsk φ hz hp he
  obtain ⟨Ω, hΩ⟩ := h.metric
  obtain ⟨V, hV⟩ := he
  have hc : PotentialCover Ω φ (V • μ) :=
    fun x => ⟨U x, p x, (h x).2.1, hΩ x, hp x, hV x⟩
  have hs := hc.solves hμ hz
  have hi : Kolodziej.SkodaBound Ω μ α A :=
    fun ψ hψ hψ0 => hsk ψ hψ0 fun x => ((hΩ x).perturb hψ).positive
  exact ⟨hs.isPotential.1.continuous, (hb Ω μ φ hs hi).2⟩

end UniformSkoda.MongeAmpere
