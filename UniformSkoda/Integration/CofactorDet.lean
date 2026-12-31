module

public import UniformSkoda.Integration.DerivRules
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Tactic

/-!
# Differentiating a determinant in changing complex coordinates

Li §2.3, Proposition 2.4. The row formula uses only multilinearity.
In particular it applies to a determinant computing an entry of the
adjugate even when the matrix with one replaced row is singular.
-/

public section
noncomputable section

open Filter Set Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

namespace UniformSkoda.Integration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {U : Set (ι → ℂ)} {x : ι → ℂ}
  {H : (ι → ℂ) → Matrix ι ι ℂ}

omit [DecidableEq ι] in
theorem contDiffOn_entry {n : ℕ∞ω} (hH : ContDiffOn ℝ n H U) (i j : ι) :
    ContDiffOn ℝ n (fun y => H y i j) U :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp_contDiffOn hH

private def detRows : ContinuousMultilinearMap ℂ (fun _ : ι => ι → ℂ) ℂ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := by
    change Continuous (fun A : ι → ι → ℂ => (Matrix.of A).det)
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)

theorem contDiffOn_det {n : ℕ∞ω}
    (hH : ∀ i j, ContDiffOn ℝ n (fun y => H y i j) U) :
    ContDiffOn ℝ n (fun y => (H y).det) U := by
  have h : ContDiffOn ℝ n (fun y i j => H y i j) U :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => hH i j
  exact (detRows.contDiff.restrict_scalars ℝ).comp_contDiffOn h

/-- Holomorphic derivative of the determinant as a sum of row replacements. -/
theorem dz_det (hH : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x) (i : ι) :
    dz i (fun y => (H y).det) x =
      ∑ k, ((H x).updateRow k (fun l => dz i (fun y => H y k l) x)).det := by
  let B := fun y k l => H y k l
  let D : (ι → ℂ) →L[ℝ] (ι → ι → ℂ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun l =>
      fderiv ℝ (fun y => H y k l) x
  have hD : HasFDerivAt B D x := by
    apply (hasFDerivAt_pi (φ := fun k y l => H y k l)).mpr
    intro k
    exact (hasFDerivAt_pi (φ := fun l y => H y k l)).mpr fun l =>
      (hH k l).hasFDerivAt
  let L := detRows.linearDeriv (B x)
  have he (v : ι → ℂ) : fderiv ℝ (fun y => (H y).det) x v = L (D v) := by
    change fderiv ℝ (detRows ∘ B) x v = _
    rw [(((detRows.hasFDerivAt (B x)).restrictScalars ℝ).comp x hD).fderiv]
    rfl
  rw [dz, he, he, ← smul_eq_mul, ← map_smul, ← map_sub]
  exact detRows.linearDeriv_apply (B x) (D (axis i) - Complex.I • D (Complex.I • axis i))

/-- Computing the adjugate with a fixed row in the transposed matrix
keeps the differentiated index in the position of the replaced row. -/
theorem adjugate_entry_eq (A : Matrix ι ι ℂ) (i j : ι) :
    A.adjugate i j = (Aᵀ.updateRow i (axis j)).det :=
  (congrArg (fun M : Matrix ι ι ℂ => M j i) (Matrix.adjugate_transpose A)).trans
    (Matrix.adjugate_apply _ j i)

theorem contDiffOn_adjugate_entry {n : ℕ∞ω}
    (hH : ∀ i j, ContDiffOn ℝ n (fun y => H y i j) U) (i j : ι) :
    ContDiffOn ℝ n (fun y => (H y).adjugate i j) U := by
  simp only [adjugate_entry_eq]
  apply contDiffOn_det (H := fun y => (H y)ᵀ.updateRow i (axis j))
  intro k l
  by_cases hk : k = i
  · simp only [updateRow_apply, hk]
    exact contDiffOn_const
  · simp only [updateRow_apply, hk, transpose_apply]
    exact hH l k

end UniformSkoda.Integration
