module

public import UniformSkoda.TestFunction.MetricMatrix
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Inverse Hermitian metric and an orthonormal frame

The sum of the outer products of the frame vectors equals the inverse
of the Gram matrix. This relates coordinate traces computed by frames
to the adjugate that occurs in integration by parts.
-/

public section
noncomputable section

open Matrix UniformSkoda.TestFunction
open scoped ComplexOrder

namespace UniformSkoda.Integration

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

theorem det_real (hH : H.PosDef) : (H.det.re : ℂ) = H.det :=
  Complex.ext rfl ((Complex.pos_iff.mp hH.det_pos).2)

theorem adjugate_eq (hH : H.PosDef) : H.adjugate = H.det • H⁻¹ := by
  have hn : H.det ≠ 0 := hH.det_pos.ne'
  rw [H.nonsing_inv_apply (isUnit_iff_ne_zero.mpr hn), smul_smul]
  simp [hn]

theorem adjugate_pos (hH : H.PosDef) : H.adjugate.PosDef := by
  rw [adjugate_eq hH]
  exact hH.inv.smul hH.det_pos

omit [DecidableEq ι] in
theorem matrixLength_coe (hH : H.PosDef) (v : ι → ℂ) :
    (matrixLength H v : ℂ) = star v ⬝ᵥ (H *ᵥ v) :=
  Complex.ext rfl (Complex.nonneg_iff.mp (hH.posSemidef.dotProduct_mulVec_nonneg v)).2

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {e : Fin n → Fin n → ℂ}

/-- A frame as a matrix of column vectors. -/
@[expose] def columns (e : Fin n → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => e j i

theorem columns_mulVec (e : Fin n → Fin n → ℂ) (c : Fin n → ℂ) :
    columns e *ᵥ c = ∑ j, c j • e j := by
  ext i
  simp [columns, mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem unitary_columns (hA : A.PosDef) (he : IsFrame (matrixLength A) ⊤ e) :
    (columns e)ᴴ * A * columns e = 1 := by
  apply Matrix.ext_iff_dotProduct_mulVec_of_complex.mpr
  intro c
  have h1 : star c ⬝ᵥ c = ↑(∑ j, ‖c j‖ ^ 2) := by
    rw [dotProduct, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Complex.ofReal_pow]
      exact Complex.conj_mul' (c j)
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, one_mulVec, h1, ← he.norm_sq,
    ← columns_mulVec, matrixLength_coe hA, star_mulVec, dotProduct_mulVec]

theorem inverse_columns (hA : A.PosDef) (he : IsFrame (matrixLength A) ⊤ e) :
    A⁻¹ = columns e * (columns e)ᴴ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_assoc]
  exact mul_eq_one_comm.mp (unitary_columns hA he)

theorem adjugate_columns (hA : A.PosDef) (he : IsFrame (matrixLength A) ⊤ e)
    (i j : Fin n) :
    A.adjugate i j = A.det * ∑ k, e k i * star (e k j) := by
  rw [adjugate_eq hA, inverse_columns hA he, Matrix.smul_apply, Matrix.mul_apply]
  rfl

end UniformSkoda.Integration
