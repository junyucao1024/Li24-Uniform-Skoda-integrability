module

public import UniformSkoda.Integration.Inverse
public import UniformSkoda.Integration.Mixed
import Mathlib.Tactic

/-!
# Levi trace times determinant

In coordinate volume the contraction matrix is the adjugate of the
metric. The result is independent of all choices of unitary frame.
-/

public section
noncomputable section

open Matrix Complex UniformSkoda.TestFunction
open scoped ComplexOrder

namespace UniformSkoda.Integration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Contract the mixed Hessian with a coefficient matrix. -/
@[expose] def contract (A : Matrix ι ι ℂ) (f : (ι → ℂ) → ℝ) (x : ι → ℂ) : ℝ :=
  (∑ i, ∑ j, A i j * dd i j (fun y => (f y : ℂ)) x).re

omit [DecidableEq ι] in
theorem sum_matrix_order {κ : Type*} [Fintype κ] (a : ι → ι → κ → ℂ) :
    (∑ i, ∑ j, ∑ k, a i j k) = ∑ k, ∑ i, ∑ j, a i j k := by
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Contraction against a positive sum of rank-one matrices. The identity
itself is algebraic and also holds for signed coefficients. -/
theorem contract_eq_sum {m : ℕ} {M : Matrix ι ι ℂ} {v : Fin m → ι → ℂ} {c : Fin m → ℝ}
    (hM : ∀ i j, M i j = ∑ k, (c k : ℂ) * v k i * star (v k j))
    {f : (ι → ℂ) → ℝ} {x : ι → ℂ} (hf : ContDiffAt ℝ 2 f x) :
    contract M f x = ∑ k, c k * levi f x (v k) := by
  simp only [contract, hM, Finset.sum_mul]
  rw [sum_matrix_order, re_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hre (s : ℝ) (z : ℂ) : ((s : ℂ) * z).re = s * z.re := by simp
  rw [← sum_dd_eq_levi hf (v k), ← hre]
  simp only [Finset.mul_sum, mul_assoc]

theorem contract_adjugate {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    {e : Fin n → Fin n → ℂ} (hH : H.PosDef) (he : IsFrame (matrixLength H) ⊤ e)
    {f : (Fin n → ℂ) → ℝ} {x : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f x) :
    contract H.adjugate f x = H.det.re * leviTrace f x e := by
  have hA : ∀ i j, H.adjugate i j = ∑ k, (H.det.re : ℂ) * e k i * star (e k j) := by
    intro i j
    rw [adjugate_columns hH he, det_real hH, Finset.mul_sum]
    simp only [mul_assoc]
  rw [contract_eq_sum (c := fun _ => H.det.re) hA hf, leviTrace, Finset.mul_sum]

/-- For a local potential with `i∂∂̄φ = ω` the contracted trace is
`4n det H`. The transpose reflects the convention `vᴴ H v`. -/
theorem contract_potential {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    {φ : (Fin n → ℂ) → ℝ} {x : Fin n → ℂ}
    (hφ : ∀ i j, dd i j (fun y => (φ y : ℂ)) x = 4 * H j i) :
    contract H.adjugate φ x = 4 * n * H.det.re := by
  have ht : ∀ i, (∑ j, H.adjugate i j * dd i j (fun y => (φ y : ℂ)) x) = 4 * H.det := by
    intro i
    have he : (H.adjugate * H) i i = H.det := by
      rw [Matrix.adjugate_mul]
      simp
    calc
      _ = 4 * ((H.adjugate * H) i i) := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hφ]
        ring
      _ = _ := by rw [he]
  simp [contract, ht]
  ring

end UniformSkoda.Integration
