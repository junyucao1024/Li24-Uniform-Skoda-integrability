module

public import UniformSkoda.Kolodziej.Contact
import Mathlib.Tactic.TypeStar

/-!
# A strictly positive density concentrated on a sublevel

Keep a positive constant in the right hand side so that one can apply
the smooth Calabi conjecture. The slack in the mass hypothesis exactly
pays for this constant. Neither the derivatives of the cutoff nor a
Sobolev constant enters the sublevel estimate.
-/

public section
noncomputable section

open scoped Manifold ContDiff
open MeasureTheory Set

namespace UniformSkoda.Kolodziej

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

omit [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M] in
theorem cutoff {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ) ∞ φ)
    (μ : Measure M) [IsProbabilityMeasure μ] {s t v : ℝ}
    (ht : 0 < t) (hm : μ.real {x | φ x < -s} < v) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ) ∞ f ∧
      (∀ x, 0 < f x) ∧ (∫ x, f x ∂μ) = 1 ∧ ∀ x, φ x < -s - t → 1 < v * f x := by
  let U := {x | φ x < -s}
  have hU : MeasurableSet U := (isOpen_lt hφ.continuous continuous_const).measurableSet
  let χ (x : M) := Real.smoothTransition ((-s - φ x) / t)
  have hs : ContDiff ℝ ∞ (fun y : ℝ => (-s - y) / t) :=
    (contDiff_const.sub contDiff_id).div_const _
  have hχ : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ) ∞ χ :=
    (Real.smoothTransition.contDiff.comp hs).comp_contMDiff hφ
  have hi : Integrable χ μ :=
    hχ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace χ)
  have hle : ∫ x, χ x ∂μ ≤ μ.real U := by
    rw [← integral_indicator_one hU]
    apply integral_mono hi ((integrable_const _).indicator hU)
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact Real.smoothTransition.le_one _
    · rw [indicator_of_notMem hx]
      have hx' : -s ≤ φ x := le_of_not_gt hx
      exact (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx') ht.le)).le
  let δ := (v - μ.real U) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hm)
  let b := ∫ x, χ x + δ ∂μ
  have hb : b = (∫ x, χ x ∂μ) + δ := by
    unfold b
    rw [integral_add hi (integrable_const δ),
      integral_const, probReal_univ, one_smul]
  have hb₀ : 0 < b := by
    rw [hb]
    exact add_pos_of_nonneg_of_pos (integral_nonneg fun _ => Real.smoothTransition.nonneg _) hδ
  have hb₁ : b < v := by
    change μ.real U < v at hm
    rw [hb]
    unfold δ
    linarith
  have hsm : ContDiff ℝ ∞ (fun y : ℝ => (y + δ) / b) :=
    (contDiff_id.add contDiff_const).div_const _
  refine ⟨fun x => (χ x + δ) / b, hsm.comp_contMDiff hχ,
    fun x => div_pos (add_pos_of_nonneg_of_pos (Real.smoothTransition.nonneg _) hδ) hb₀, ?_, ?_⟩
  · rw [integral_div]
    exact div_self hb₀.ne'
  intro x hx
  have hx' : χ x = 1 := Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ ht).mpr (by linarith))
  change 1 < v * ((χ x + δ) / b)
  rw [hx', ← mul_div_assoc, lt_div_iff₀ hb₀, one_mul]
  exact hb₁.trans_le (le_mul_of_one_le_right (hb₀.trans hb₁).le (le_add_of_nonneg_right hδ.le))

end UniformSkoda.Kolodziej
