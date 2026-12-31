module

public import UniformSkoda.Kolodziej.Contact

/-!
# The normalized complex Monge–Ampère equation

Both sides are Borel measures. The common factor `1/n!` in the Kähler
volume cancels. Probability and full support follow from the equation.
-/

@[expose] public section
noncomputable section

open scoped Manifold ContDiff ENNReal
open MeasureTheory Set

namespace UniformSkoda.Kolodziej

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
variable [MeasurableSpace M] [T2Space M] [CompactSpace M]
variable {Ω : KahlerForm n M} {μ : Measure M} {φ : M → ℝ}

/-- Equality of measures in Li, Theorem 3.1, with the chosen normalization. -/
def Solves (Ω : KahlerForm n M) (μ : Measure M) (φ : M → ℝ) : Prop :=
  Normalized φ ∧ ∃ hφ : Ω.IsPotential φ,
    (Ω.perturb φ hφ).volume = Ω.volume univ • μ

theorem Solves.isPotential (h : Solves Ω μ φ) : Ω.IsPotential φ :=
  h.2.choose

theorem Solves.volume_eq (h : Solves Ω μ φ) :
    (Ω.perturb φ h.isPotential).volume = Ω.volume univ • μ :=
  h.2.choose_spec

variable [BorelSpace M]

theorem volume_invariant (hφ : Ω.IsPotential φ) :
    (Ω.perturb φ hφ).volume univ = Ω.volume univ := by
  have hi : Integrable (Ω.mongeAmpere φ) Ω.volume :=
    (KahlerForm.contMDiff_mongeAmpere hφ.1).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [KahlerForm.volume_perturb hφ, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x => (KahlerForm.mongeAmpere_pos hφ x).le),
    KahlerForm.integral_mongeAmpere hφ, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem Solves.probability (h : Solves Ω μ φ) : IsProbabilityMeasure μ := by
  obtain ⟨p, -⟩ := h.1.1
  have : Nonempty M := ⟨p⟩
  have hp := isOpen_univ.measure_pos Ω.volume univ_nonempty
  have he := volume_invariant h.isPotential
  rw [h.volume_eq, smul_apply, smul_eq_mul] at he
  refine ⟨(ENNReal.mul_right_inj hp.ne' (measure_ne_top _ _)).mp ?_⟩
  simpa using he

theorem Solves.openPos (h : Solves Ω μ φ) : μ.IsOpenPosMeasure := by
  constructor
  intro U ho hne hu
  have hp := ho.measure_pos (Ω.perturb φ h.isPotential).volume hne
  rw [h.volume_eq, smul_apply, hu, smul_zero] at hp
  exact (lt_irrefl _ hp)

end UniformSkoda.Kolodziej
