module

public import UniformSkoda.MongeAmpere.LocalMetric

/-!
# Recovering the normalized global equation

Patch the volume tests of the perturbed local potentials. Evaluating
the resulting equality on the whole manifold determines the single
unknown multiplier from the total background volume.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere


variable {d n : ℕ} {M : Type*} [TopologicalSpace M]
  {j : M → Point d} {e e' : OpenPartialHomeomorph M (Space n)} {u : M → ℝ}
  {U : Set M} {x : M}

variable [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
  {Ω : KahlerForm n M} {φ : M → ℝ}
local notation "χ" => chartAt (Space n)
local notation "Iℝ" => 𝓘(ℝ, Space n)


theorem LocalMetric.center (h : LocalMetric Ω x U u) (hx : x ∈ U)
    (hp : PositiveIn (χ x) U (φ + u)) :
    ContMDiffAt Iℝ 𝓘(ℝ) ∞ φ x ∧ (Ω x + mddbar n φ x).IsPositive := by
  obtain ⟨hf, hd⟩ := hp _ hx
  have hu := h.smooth _ hx
  have hφ : ContMDiffAt Iℝ 𝓘(ℝ) ∞ φ x := by
    simpa only [Pi.add_apply, add_sub_cancel_right] using (smoothAt_iff.mpr hf).sub hu
  have hw := (at_center hf).mp hd
  rw [sum_at_center hφ hu, ← h.eq _ hx] at hw
  exact ⟨hφ, hw⟩

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {μ : Measure M} {V : ℝ≥0∞}

/-- Local volume tests, expressed in the chosen manifold charts. -/
@[expose] def PotentialCover (Ω : KahlerForm n M) (φ : M → ℝ) (ν : Measure M) : Prop :=
  ∀ x : M, ∃ (U : Set M) (u : M → ℝ), x ∈ U ∧ LocalMetric Ω x U u ∧
    PositiveIn (χ x) U (φ + u) ∧ EquationIn (χ x) U (φ + u) ν

omit [BorelSpace M] [T2Space M] [CompactSpace M] in
theorem PotentialCover.potential (h : PotentialCover Ω φ μ) : Ω.IsPotential φ := by
  have H (x : M) : ContMDiffAt Iℝ 𝓘(ℝ) ∞ φ x ∧ (Ω x + mddbar n φ x).IsPositive := by
    obtain ⟨U, u, hx, hu, hp, -⟩ := h x
    exact hu.center hx hp
  exact ⟨fun x => (H x).1, fun x => (H x).2⟩

theorem PotentialCover.volume_eq (h : PotentialCover Ω φ μ) :
    (Ω.perturb φ h.potential).volume = μ := by
  apply measure_eq_of_local
  intro x
  obtain ⟨U, u, hx, hu, -, hv⟩ := h x
  refine ⟨U, hu.isOpen, hx, restrict_eq_of_measurable hu.isOpen.measurableSet ?_⟩
  intro S hs hS
  exact ((hu.perturb h.potential).equation S hs hS).trans (hv S hs hS).symm

theorem PotentialCover.mass (h : PotentialCover Ω φ (V • μ)) (hμ : IsProbabilityMeasure μ) :
    V = Ω.volume univ := by
  have hV := Kolodziej.volume_invariant h.potential
  rwa [h.volume_eq, smul_apply, measure_univ, smul_eq_mul, mul_one] at hV

theorem PotentialCover.solves (h : PotentialCover Ω φ (V • μ)) (hμ : IsProbabilityMeasure μ)
    (hz : IsGreatest (range φ) 0) : Kolodziej.Solves Ω μ φ :=
  ⟨hz, h.potential, h.volume_eq.trans (congrArg (· • μ) (h.mass hμ))⟩

end UniformSkoda.MongeAmpere
