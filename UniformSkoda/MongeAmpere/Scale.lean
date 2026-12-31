module

public import UniformSkoda.MongeAmpere.Coordinates
public import UniformSkoda.MongeAmpere.ChartDensity

/-!
# Scaling the normalized solution

Multiplying the Kähler class by a positive constant multiplies both
the potential and each local weight by that same constant. The
determinant and the total volume acquire the same n-th power.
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

theorem hessian_smul {f : Space n → ℝ} {z : Space n}
    (hf : ContDiffAt ℝ 2 f z) (r : ℝ) :
    hessian (r • f) z = r • hessian f z := by
  rw [hessian_eq (show ContDiffAt ℝ 2 (r • f) z from hf.const_smul r), hessian_eq hf,
    complexHessian, ddbar_smul hf, ContinuousAlternatingMap.coeffMatrix_smul, complexHessian]

theorem PositiveIn.smul (h : PositiveIn e U u) {r : ℝ} (hr : 0 < r) :
    PositiveIn e U (r • u) := by
  intro y hy
  obtain ⟨hd, hp⟩ := h y hy
  refine ⟨hd.const_smul r, ?_⟩
  change (hessian (r • (u ∘ e.symm)) (e y)).PosDef
  rw [hessian_smul (hd.of_le (by simp))]
  exact hp.smul hr

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

theorem EquationIn.smul (h : EquationIn e U u μ) (hp : PositiveIn e U u) (hU : U ⊆ e.source)
    {r : ℝ} (hr : 0 < r) : EquationIn e U (r • u) (ENNReal.ofReal (r ^ n) • μ) := by
  intro S hs hS
  rw [smul_apply, smul_eq_mul, h S hs hS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun (chart_image_measurable e hs (hS.trans hU))
  rintro _ ⟨y, hy, rfl⟩
  have hd := (hp y (hS hy)).1
  dsimp only
  rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _),
    show (r • u) ∘ e.symm = r • (u ∘ e.symm) from rfl, hessian_smul (hd.of_le (by simp)),
    Matrix.det_smul_of_tower, Fintype.card_fin, Complex.real_smul, Complex.re_ofReal_mul]
  exact congrArg ENNReal.ofReal (mul_left_comm _ _ _)

theorem Equation.change_length {m : ℕ} {φ : M → ℝ} {t τ : ℂ}
    (h : Equation n j m t μ φ) (ht : 0 < logLength t) (hτ : 0 < logLength τ) :
    Equation n j m τ μ ((logLength t / logLength τ) • φ) := by
  let r := logLength t / logLength τ
  have hr := div_pos ht hτ
  obtain ⟨hμ, ⟨⟨p, hp⟩, hz⟩, V, hV, hf, hv⟩ := h
  have hm : 0 < ENNReal.ofReal (r ^ n) := ENNReal.ofReal_pos.mpr (pow_pos hr _)
  refine ⟨hμ, ⟨⟨p, by simp [hp]⟩, ?_⟩, _, ENNReal.mul_pos hm.ne' hV.ne', ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top hf, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (hz (mem_range_self x))
  intro x
  obtain ⟨e, i, U, ha, ho, hx, hU, hi, hg, hd⟩ := hv x
  have hw : weight j m τ i = r • weight j m t i := by
    funext y
    simp only [weight, Pi.smul_apply, smul_eq_mul, r]
    field_simp
  refine ⟨e, i, U, ha, ho, hx, hU, hi, ?_⟩
  rw [hw, ← smul_add, mul_smul]
  exact ⟨hg.smul hr, hd.smul hg hU hr⟩

end UniformSkoda.MongeAmpere
