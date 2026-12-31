module

public import UniformSkoda.MongeAmpere.Coordinates
import Mathlib.RingTheory.Complex

/-!
# Holomorphic changes of variables for the complex determinant

The transpose and conjugate factors in the Hermitian matrix produce
the real Jacobian used in the change of Lebesgue variables. Compare
CalabiYau.Geometry.Kahler.Volume and UniformSkoda.WeightedPowerJacobian.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

open ContinuousAlternatingMap

variable {n : ℕ}

theorem hessian_comp {f : Space n → ℝ} {ψ : Space n → Space n} {z : Space n}
    (hψ : AnalyticAt ℂ ψ z) (hf : ContDiffAt ℝ 2 f (ψ z)) :
    hessian (f ∘ ψ) z = (EuclideanSpace.clmMatrix (fderiv ℂ ψ z)).transpose *
      hessian f (ψ z) * (EuclideanSpace.clmMatrix (fderiv ℂ ψ z)).map star := by
  have hd := (show ContDiffAt ℂ 2 ψ z from hψ.contDiffAt).restrict_scalars ℝ
  rw [hessian_eq (hf.comp z hd), hessian_eq hf, complexHessian, complexHessian,
    ddbar_comp_holomorphic (hψ.eventually_analyticAt.mono fun _ hw => hw.differentiableAt) hf,
    (isOneOne_ddbar hf).coeffMatrix_compContinuousLinearMap]

theorem jacobian_eq (A : Space n →L[ℂ] Space n) :
    |(A.restrictScalars ℝ).det| = Complex.normSq (EuclideanSpace.clmMatrix A).det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  have h : EuclideanSpace.clmMatrix A = LinearMap.toMatrix b b A.toLinearMap := by
    ext i j
    simp [b, EuclideanSpace.clmMatrix, LinearMap.toMatrix_apply]
  rw [h, LinearMap.det_toMatrix]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq]

theorem det_hessian_comp {f : Space n → ℝ} {ψ : Space n → Space n} {z : Space n}
    (hψ : AnalyticAt ℂ ψ z) (hf : ContDiffAt ℝ 2 f (ψ z)) :
    (hessian (f ∘ ψ) z).det.re = |(fderiv ℝ ψ z).det| * (hessian f (ψ z)).det.re := by
  let A := EuclideanSpace.clmMatrix (fderiv ℂ ψ z)
  have hd : (A.map star).det = star A.det := by
    simpa using ((starRingEnd ℂ).map_det A).symm
  have he : (hessian (f ∘ ψ) z).det =
      (Complex.normSq A.det : ℂ) * (hessian f (ψ z)).det := by
    rw [hessian_comp hψ hf, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd,
      ← Complex.mul_conj]
    change A.det * _ * star A.det = A.det * star A.det * _
    ring
  rw [he, (hψ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv, jacobian_eq]
  simp [A]

end UniformSkoda.MongeAmpere
