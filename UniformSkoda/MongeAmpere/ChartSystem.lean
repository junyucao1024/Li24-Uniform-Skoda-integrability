module

public import UniformSkoda.MongeAmpere.Singular
public import UniformSkoda.MongeAmpere.Realization
public import UniformSkoda.MongeAmpere.Equivalence
public import UniformSkoda.Fixed.Link

/-!
# A common coordinate system for (1) and the equation

The same local weights describe the normalized singular functions,
the smooth solutions, the background form and the volume equation.
The analytic and algebraic tests are equivalent in both directions.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme
open UniformSkoda.Punctured UniformSkoda.Punctured.ComplexFibre

namespace UniformSkoda.MongeAmpere

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] {n d m : ℕ} {t : ℂ}
  [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
  {j : M → Point d} {Ω : KahlerForm n M} {μ : Measure M}
  {U : M → Set M} {P : M → M → ℝ}

local notation "χ" => chartAt (Space n)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
theorem IsFS.representatives (hΩ : IsFS j m t Ω) (hj : Compatible n j) :
    ∃ (U : M → Set M) (P : M → M → ℝ), (∀ x, x ∈ U x) ∧
      ∀ x, LocalMetric Ω x (U x) (P x) := by
  choose i hi using fun x => Projective.cover (j x)
  refine ⟨fun x => (χ x).source ∩ j ⁻¹' patch (i x), fun x => weight j m t (i x),
    fun x => ⟨mem_chart_source _ _, hi x⟩, ?_⟩
  exact fun x => hΩ.localMetric hj
    ((χ x).open_source.inter ((open_patch _).preimage hj.1)) inter_subset_left fun _ hy => hy.2

/-- Exactly the equation of `theorem_3_1_psh`. -/
@[expose] def SolvesIn (n : ℕ) [ChartedSpace (Space n) M] (U : M → Set M)
    (P : M → M → ℝ) (μ : Measure M) (φ : M → ℝ) : Prop :=
  sSup (range φ) = 0 ∧ (∀ x, PositiveIn (chartAt (Space n) x) (U x) (φ + P x)) ∧
    ∃ V : ℝ≥0∞, ∀ x, EquationIn (chartAt (Space n) x) (U x) (φ + P x) (V • μ)

theorem equation_iff_solvesIn (hj : Compatible n j) (hΩ : IsFS j m t Ω)
    (hx : ∀ x, x ∈ U x) (hp : ∀ x, LocalMetric Ω x (U x) (P x))
    (hμ : IsProbabilityMeasure μ) {φ : M → ℝ} :
    Equation n j m t μ φ ↔ SolvesIn n U P μ φ := by
  rw [equation_iff hj hΩ]
  constructor
  · intro h
    refine ⟨IsGreatest.csSup_eq h.1, fun x => ((hp x).perturb h.isPotential).positive,
      Ω.volume univ, fun x => ?_⟩
    rw [← h.volume_eq]
    exact ((hp x).perturb h.isPotential).equation
  · rintro ⟨hz, hs, V, he⟩
    have hc : PotentialCover Ω φ (V • μ) := fun x => ⟨U x, P x, hx x, hp x, hs x, he x⟩
    have := nonempty_of_isProbabilityMeasure μ
    have hm := (isCompact_range hc.potential.1.continuous).isGreatest_sSup (range_nonempty φ)
    rw [hz] at hm
    exact hc.solves hμ hm

end UniformSkoda.MongeAmpere

namespace UniformSkoda.Punctured.ComplexFibre

attribute [local instance] MvPolynomial.gradedAlgebra
open MongeAmpere

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {d : ℕ}

/-- Li 1.3 and 1.4 in a common atlas with the actual Kähler form and
the same choice of local potentials in both assertions. -/
@[expose] def JointCharts (e : Z ⟶ ProjectiveScheme.Space ℂ d)
    (he : e ≫ projection ℂ d = complexBase π)
    (n m : ℕ) (t : ℂ) (μ : Measure (ComplexFibre π q)) (α A C : ℝ) : Prop :=
    ∃ _c : ChartedSpace (MongeAmpere.Space n) (ComplexFibre π q),
    ∃ _i : IsManifold 𝓘(ℂ, MongeAmpere.Space n) ω (ComplexFibre π q),
    ∃ (U : ComplexFibre π q → Set (ComplexFibre π q))
      (P : ComplexFibre π q → ComplexFibre π q → ℝ),
      ∃ Ω : KahlerForm n (ComplexFibre π q),
        Compatible n (toProjective (q := q) e he) ∧ IsFS (toProjective e he) m t Ω ∧
        (∀ x, x ∈ U x ∧ LocalMetric Ω x (U x) (P x)) ∧ LocalKahler n U P ∧
        (∀ u, Normalized e he m t u ↔ Psh n U P u) ∧
        (∀ u, Psh n U P u → (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal A) ∧
        (∀ φ, Equation n (toProjective e he) m t μ φ ↔ SolvesIn n U P μ φ) ∧
        (∃! φ, SolvesIn n U P μ φ) ∧
        ∀ φ, SolvesIn n U P μ φ → Continuous φ ∧ (∀ x, |φ x| ≤ C) ∧
          ∀ ν : Measure (ComplexFibre π q), eLpNorm φ ⊤ ν ≤ ENNReal.ofReal C

/-- Choose the constant before the fibre. Apply Theorem 3.1 with its
full hypothesis (1) on the very same coordinate domains and potentials. -/
theorem joint_charts (n : ℕ) {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ComplexPoint R} [T2Space (ComplexFibre π q)]
      [CompactSpace (ComplexFibre π q)] [ConnectedSpace (ComplexFibre π q)]
      {d m : ℕ} {t : ℂ} {e : Z ⟶ ProjectiveScheme.Space ℂ d} [IsPreimmersion e]
      {he : e ≫ projection ℂ d = complexBase π} {μ : Measure (ComplexFibre π q)}
      [IsProbabilityMeasure μ], VolumeAtlas n (toProjective e he) μ →
      0 < m → 0 < logLength t →
      (∀ u, Normalized e he m t u →
        (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal A) →
      JointCharts e he n m t μ α A C := by
  obtain ⟨C, hC, hb⟩ := theorem_3_1_psh.{0} n hα hA
  refine ⟨C, hC, ?_⟩
  intro q _ _ _ d m t e _ he μ hμ ha hm ht hi
  obtain ⟨hc, hi', hj, -, Ω, hΩ, hs⟩ := ha.realization
    (isEmbedding_toProjective e he).continuous hm ht
  obtain ⟨φ, hφ, huniq⟩ := unique_solution hj hΩ hs
  obtain ⟨U, P, hx, hp⟩ := hΩ.representatives hj
  have hk := LocalKahler.of_metric hx hp
  have hu (u) := normalized_iff_local (u := u) hj hΩ hx hp
  have hsk (u) (hu' : Psh n U P u) := hi u ((hu u).mpr hu')
  have hv (ψ) := equation_iff_solvesIn (φ := ψ) hj hΩ hx hp hμ
  refine ⟨hc, hi', U, P, Ω, hj, hΩ, fun x => ⟨hx x, hp x⟩, hk, hu, hsk, hv,
    ⟨φ, (hv φ).mp hφ, fun ψ h => huniq ψ ((hv ψ).mpr h)⟩, ?_⟩
  exact fun ψ h => hb U P hk μ hμ hsk ψ h.1 h.2.1 h.2.2

end UniformSkoda.Punctured.ComplexFibre
