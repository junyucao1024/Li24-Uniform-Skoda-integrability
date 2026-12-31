module

public import UniformSkoda.Kolodziej.Connected
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Li, Theorem 3.1

The conclusion holds as a pointwise bound, a sup norm bound and an
essential sup norm bound for every Borel measure. The quantifier over
manifolds follows the choice of the constant, as required for degenerations.
-/

public section
noncomputable section

open scoped Manifold ContDiff ENNReal
open MeasureTheory Set

namespace UniformSkoda.Kolodziej

theorem linfty_of_pointwise {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [BorelSpace M] {φ : M → ℝ} (hφ : Continuous φ) {C : ℝ} (hb : ∀ x, |φ x| ≤ C)
    (ν : Measure M) : eLpNorm φ ∞ ν ≤ ENNReal.ofReal C := by
  rw [eLpNorm_exponent_top hφ.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hb x)

end UniformSkoda.Kolodziej

namespace UniformSkoda.Original

open Kolodziej

universe u

/-- Kołodziej's estimate for the smooth Kähler potentials of Li's
Theorem 3.1. Only the smooth strictly positive tests from (1) are used. -/
theorem theorem_3_1 (n : ℕ) {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
      [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
      [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
      (Ω : KahlerForm n M) (μ : Measure M) (φ : M → ℝ) (h : Solves Ω μ φ),
      SkodaBound Ω μ α A →
        ‖(⟨φ, h.isPotential.1.continuous⟩ : C(M, ℝ))‖ ≤ C ∧ (∀ x, |φ x| ≤ C) ∧
        ∀ ν : Measure M, eLpNorm φ ∞ ν ≤ ENNReal.ofReal C := by
  have hp : 0 < 5 * scale n α A := mul_pos (by norm_num) (scale_pos n hα hA)
  refine ⟨_, hp, ?_⟩
  intro M _ _ _ _ _ _ _ Ω μ φ h hb
  have := h.connected hα hA hb
  have he := estimate h hα hA hb
  refine ⟨(ContinuousMap.norm_le _ hp.le).mpr ?_, he, linfty_of_pointwise h.isPotential.1.continuous he⟩
  intro x
  exact (Real.norm_eq_abs _).trans_le (he x)

end UniformSkoda.Original
