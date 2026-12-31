module

public import UniformSkoda.Toroidal.Coverage

/-!
# A compact ambient space for the projective graph

Represent a projective point by a bounded rank-one matrix. Ratios in a
chart can be read from a single column. No quotient choices are needed
for convergence or metrizability.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Metric

abbrev MatrixBox (A : Type*) := A → A → ℂ

namespace MatrixBox

variable {A : Type*} [Fintype A]

@[expose] def line (z : A → ℂ) : MatrixBox A :=
  fun i j => z i * star (z j) / (‖z‖ : ℂ) ^ 2

@[expose] def read (i : A) (u : MatrixBox A) (j : A) : ℂ := u j i / u i i

theorem bounded (z : A → ℂ) : line z ∈ closedBall (0 : MatrixBox A) 1 := by
  rw [mem_closedBall_zero_iff]
  by_cases h : z = 0
  · simp [h,show line (0 : A → ℂ) = 0 by ext; simp [line]]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  simp only [line,norm_div,norm_mul,norm_star,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg z)]
  rw [div_le_iff₀ (by positivity),one_mul,pow_two]
  exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)

theorem scaling (z : A → ℂ) {c : ℂ} (hc : c ≠ 0) : line (c • z) = line z := by
  have h : c * star c = (‖c‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj c
  ext i j
  simp only [line,Pi.smul_apply,smul_eq_mul,norm_smul,Complex.ofReal_mul,mul_pow,
    star_mul,← h]
  rw [show c * z i * (star (z j) * star c) = (c * star c) * (z i * star (z j)) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hc (star_ne_zero.mpr hc))]

theorem diag_iff (z : A → ℂ) (i : A) : line z i i ≠ 0 ↔ z i ≠ 0 := by
  refine ⟨fun h hz => h (by simp [line,hz]),fun hi => ?_⟩
  have hz : z ≠ 0 := fun h => hi (by rw [h];rfl)
  exact div_ne_zero (mul_ne_zero hi (star_ne_zero.mpr hi))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))

theorem read_line {i : A} {z : A → ℂ} (hi : z i ≠ 0) (j : A) :
    read i (line z) j = z j / z i := by
  have hz : z ≠ 0 := fun h => hi (by rw [h];rfl)
  have h : (‖z‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  rw [read,line,line,div_div_div_cancel_right₀ h,mul_div_mul_right _ _ (star_ne_zero.mpr hi)]

theorem continuousAt_line {z : A → ℂ} (hz : z ≠ 0) : ContinuousAt line z := by
  have h : (‖z‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  unfold line
  fun_prop (disch := assumption)

omit [Fintype A] in
theorem continuousAt_read {u : MatrixBox A} {i : A} (h : u i i ≠ 0) :
    ContinuousAt (read i) u := by unfold read; fun_prop (disch := assumption)

theorem cross {z : A → ℂ} {i j : A} (hi : z i ≠ 0) (hj : z j ≠ 0) (k : A) :
    read i (line z) k = read i (line z) j * read j (line z) k := by
  rw [read_line hi,read_line hi,read_line hj]
  field_simp

end MatrixBox

end UniformSkoda.Toroidal
