-- Adapted from wxkj99/calabi-yau, Comparator/Assembly.lean.
-- Retain the Monge–Ampère existence and uniqueness arguments.
-- See vendor-licenses/calabiyau/SOURCE.txt.
module

public import CalabiYau.MongeAmpere.Existence
import CalabiYau.MongeAmpere.Uniqueness
import CalabiYau.Geometry.Kahler.Sobolev.Compact
import CalabiYau.Geometry.Kahler.Sobolev.Poincare
import CalabiYau.Analysis.Elliptic.Schauder.InteriorEstimate
import CalabiYau.Geometry.Kahler.Poisson.Solvability

/-!
# Existence and uniqueness for the complex Monge–Ampère equation

Apply the global analytic estimates to the continuity method and use
Calabi's uniqueness theorem to identify solutions up to a constant.
-/

@[expose] public section

open scoped Manifold ContDiff
open Set MeasureTheory

namespace CalabiYau

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

section Measurable

variable [MeasurableSpace M] [BorelSpace M]

/-- The four global analytic inputs supply the hypotheses of Yau's conditional continuity
argument for each background Kähler form. -/
theorem mongeAmpereSolvable_of_compact (ω₀ : KahlerForm n M) :
    ω₀.MongeAmpereSolvable := by
  obtain ⟨κ, C_S, hκ, hS⟩ := sobolevInequality_of_compact ω₀
  obtain ⟨C_P, _, hP⟩ := poincareInequality_of_compact ω₀
  exact KahlerForm.mongeAmpereSolvable
    (interiorSchauderEstimate_all n) (poissonSolvable_of_compact (n := n) (M := M))
    ω₀ hκ hS hP

/-- The complex Monge–Ampère target, assembled from global existence and Calabi uniqueness. -/
theorem complexMongeAmpere_assembled (ω₀ : KahlerForm n M) (F : M → ℝ)
    (hF : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ) ∞ F)
    (hnorm : ∫ x, Real.exp (F x) ∂ω₀.volume = ω₀.volume.real univ) :
    ∃ φ : M → ℝ, ω₀.IsPotential φ ∧ (∀ x, ω₀.mongeAmpere φ x = Real.exp (F x)) ∧
      ∀ ψ : M → ℝ, ω₀.IsPotential ψ → (∀ x, ω₀.mongeAmpere ψ x = Real.exp (F x)) →
        ∃ c : ℝ, ∀ x, ψ x = φ x + c := by
  obtain ⟨φ, hsol⟩ := (mongeAmpereSolvable_of_compact ω₀) F hF hnorm
  refine ⟨φ, hsol.1, hsol.2, ?_⟩
  intro ψ hψ hψeq
  exact KahlerForm.SolvesMongeAmpere.eq_add_const hsol ⟨hψ, hψeq⟩

end Measurable

end CalabiYau
