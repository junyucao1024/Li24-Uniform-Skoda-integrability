module

public import UniformSkoda.MongeAmpere.Transition

/-!
# Comparing coordinate tests on an overlap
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

variable {W : Set M} (he : Adapted j e) (he' : Adapted j e') (hj : Continuous j)
  (hU : U ⊆ e.source) (hW : W ⊆ U) (hW' : W ⊆ e'.source)

include he he' hj hU hW hW'

theorem PositiveIn.transfer (hp : PositiveIn e U u) : PositiveIn e' W u := by
  intro y hy
  obtain ⟨hf, hd⟩ := hp y (hW hy)
  exact ⟨he.change_smooth he' hj (hU (hW hy)) (hW' hy) hf,
    he.change_positive he' hj (hU (hW hy)) (hW' hy) hf hd⟩

theorem EquationIn.transfer [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    (hp : PositiveIn e U u) (hv : EquationIn e U u μ) :
    EquationIn e' W u μ := by
  intro S hs hS
  let ψ := e ∘ e'.symm
  have hψ (x) (hx : x ∈ S) : ψ (e' x) = e x := congrArg e (e'.left_inv (hW' (hS hx)))
  have hi : InjOn ψ (e' '' S) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hyz
    rw [hψ _ hy, hψ _ hz] at hyz
    exact congrArg e' (e.injOn (hU (hW (hS hy))) (hU (hW (hS hz))) hyz)
  have hm : ψ '' (e' '' S) = e '' S := by
    rw [image_image]
    exact image_congr hψ
  have hd : ∀ z ∈ e' '' S, HasFDerivWithinAt ψ (fderiv ℝ ψ z) (e' '' S) z := by
    rintro _ ⟨y, hy, rfl⟩
    exact ((he.change_at he' hj (hU (hW (hS hy))) (hW' (hS hy))).differentiableAt.restrictScalars
      ℝ).hasFDerivAt.hasFDerivWithinAt
  have hT := chart_image_measurable e' hs (hS.trans hW')
  rw [hv S hs (hS.trans hW), ← hm, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hT hd hi]
  refine setLIntegral_congr_fun hT ?_
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  rw [hψ _ hy, he.change_det he' hj (hU (hW (hS hy))) (hW' (hS hy)) (hp y (hW (hS hy))).1,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  exact mul_left_comm _ _ _

end UniformSkoda.MongeAmpere
