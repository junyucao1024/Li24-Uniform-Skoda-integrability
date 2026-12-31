module

public import UniformSkoda.Integration.Cutoff
public import UniformSkoda.Integration.Mixed
public import PshLines.GermPshLeviPositivity
public import PshLines.SmoothDistribution
import Mathlib.Tactic

/-!
# Integration by parts against a singular potential

The input is a locally integrable PSH germ `w` with real representative
`u + β φ` almost everywhere. We move the directional Levi derivatives
from the smooth summand to the test function using two integrations by
parts. The PSH summand gives a nonnegative distribution. No approximation
of a pole by a finite value is required.
-/

public section
noncomputable section

open Set Filter MeasureTheory TopologicalSpace PshLines UniformSkoda.TestFunction
open scoped Topology Distributions ContDiff

namespace UniformSkoda.Integration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : Opens E}

private theorem global_pair {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (ψ : 𝓓(U, ℝ)) (v : E) :
    Integrable (fun x => φ x * leviForm ψ x v) μ ∧
    Integrable (fun x => ψ x * leviForm φ x v) μ ∧
    (∫ x, φ x * leviForm ψ x v ∂μ) = ∫ x, ψ x * leviForm φ x v ∂μ := by
  have hL := hφ.continuous.locallyIntegrable (μ := μ) |>.locallyIntegrableOn (U : Set E)
  refine ⟨integrable_mul_leviForm_testFunction hL ψ v, ?_, ?_⟩
  · exact ψ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ)
      (locallyIntegrableOn_leviForm_of_contDiff hφ v)
  · rw [← distributionalLeviCLM_regularDistribution_apply hL,
      distributionalLeviCLM_regularDistribution hφ, regularDistribution_apply]

/-- Two integrations by parts for a chartwise smooth potential. -/
theorem local_pair {φ : E → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    (ψ : 𝓓(U, ℝ)) (v : E) :
    Integrable (fun x => φ x * leviForm ψ x v) μ ∧
    Integrable (fun x => ψ x * leviForm φ x v) μ ∧
    (∫ x, φ x * leviForm ψ x v ∂μ) = ∫ x, ψ x * leviForm φ x v ∂μ := by
  obtain ⟨g, hg, he⟩ := extend_smooth_near (n := 2) ψ.hasCompactSupport.isCompact
    U.isOpen ψ.tsupport_subset hφ
  have e₁ : (fun x => φ x * leviForm ψ x v) = fun x => g x * leviForm ψ x v := by
    funext x
    by_cases hx : x ∈ tsupport ψ
    · rw [(he x hx).self_of_nhds]
    · rw [leviForm_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  have e₂ : (fun x => ψ x * leviForm φ x v) = fun x => ψ x * leviForm g x v := by
    funext x
    by_cases hx : x ∈ tsupport ψ
    · have h := levi_congr (he x hx) v
      rw [levi_eq_four_mul, levi_eq_four_mul] at h
      rw [mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) h]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  rw [e₁, e₂]
  exact global_pair hg ψ v

/-- The weak inequality in a constant complex direction. It includes
integrability of the signed expression being estimated. -/
theorem directional_pair {w : E → EReal} {u φ : E → ℝ} {β : ℝ}
    (hw : PlurisubharmonicOn w U)
    (hi : LocallyIntegrableOn (fun x => (w x).toReal) U μ)
    (hfin : ∀ᵐ x ∂μ.restrict U, w x ≠ ⊤ ∧ w x ≠ ⊥)
    (he : ∀ᵐ x ∂μ.restrict U, (w x).toReal = u x + β * φ x)
    (hφ : ContDiffOn ℝ 2 φ U) (ψ : 𝓓(U, ℝ)) (hψ : ∀ x, 0 ≤ ψ x) (v : E) :
    Integrable (fun x => u x * levi ψ x v + β * (ψ x * levi φ x v)) μ ∧
      0 ≤ ∫ x, u x * levi ψ x v + β * (ψ x * levi φ x v) ∂μ := by
  have hp := hw.hasNonnegativeDistributionalLevi_of_locallyIntegrable hi hfin v ψ hψ
  rw [distributionalLeviCLM_regularDistribution_apply] at hp
  obtain ⟨h₁, h₂, eq⟩ := local_pair (μ := μ) hφ ψ v
  have h₀ := integrable_mul_leviForm_testFunction hi ψ v
  have hs := (h₀.sub (h₁.const_mul β)).add (h₂.const_mul β)
  have e : (fun x => (4 : ℝ) * (((w x).toReal * leviForm ψ x v -
      β * (φ x * leviForm ψ x v)) + β * (ψ x * leviForm φ x v))) =ᵐ[μ]
      (fun x => u x * levi ψ x v + β * (ψ x * levi φ x v)) := by
    rw [ae_restrict_iff' U.isOpen.measurableSet] at he
    filter_upwards [he] with x hx
    rw [levi_eq_four_mul, levi_eq_four_mul]
    by_cases h : x ∈ tsupport ψ
    · rw [hx (ψ.tsupport_subset h)]
      ring
    · rw [leviForm_eq_zero_of_notMem_tsupport h, image_eq_zero_of_notMem_tsupport h]
      ring
  refine ⟨(hs.const_mul 4).congr e, ?_⟩
  have hdiff : Integrable (fun x => (w x).toReal * leviForm ψ x v -
      β * (φ x * leviForm ψ x v)) μ := h₀.sub (h₁.const_mul β)
  rw [← integral_congr_ae e, integral_const_mul,
    integral_add hdiff (h₂.const_mul β),
    integral_sub h₀ (h₁.const_mul β), integral_const_mul, integral_const_mul, eq,
    sub_add_cancel]
  exact mul_nonneg (by norm_num) hp

end UniformSkoda.Integration
