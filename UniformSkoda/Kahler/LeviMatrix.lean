module

public import UniformSkoda.Integration.DerivPotential
public import UniformSkoda.Integration.Mixed
public import UniformSkoda.Kahler.Data

/-!
# Recover a Hermitian matrix from a real potential

A line test gives the real Levi form. Dividing by four gives the
Hermitian quadratic form, with entries in the order used for the
graph determinant. Polarization recovers its full transition law.
-/

public section
noncomputable section

open Matrix UniformSkoda.TestFunction UniformSkoda.Integration
open scoped ContDiff ComplexOrder

namespace UniformSkoda.Kahler

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Hermitian matrices are determined by their real quadratic forms. -/
theorem ext_length {A B : Matrix ι ι ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : ∀ v, matrixLength A v = matrixLength B v) : A = B :=
  Matrix.ext_iff_dotProduct_mulVec_of_complex.mpr fun v =>
    Complex.ext (h v) ((ha.im_star_dotProduct_mulVec_self v).trans
      (hb.im_star_dotProduct_mulVec_self v).symm)

/-- For a complex-linear map, equality of Hermitian lengths implies
equality of the pairings of every pair of vectors. -/
theorem pairing_of_length {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (h : ∀ v, matrixLength B (L v) = matrixLength A v) (v u : ι → ℂ) :
    star (L v) ⬝ᵥ (B *ᵥ L u) = star v ⬝ᵥ (A *ᵥ u) := by
  classical
  let T := LinearMap.toMatrix' L
  have he (x y : ι → ℂ) :
      star x ⬝ᵥ ((Tᴴ * B * T) *ᵥ y) = star (L x) ⬝ᵥ (B *ᵥ L y) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec]
    simp only [T, LinearMap.toMatrix'_mulVec]
  have hm : Tᴴ * B * T = A := by
    apply Matrix.ext_iff_dotProduct_mulVec_of_complex.mpr
    intro x
    rw [he]
    exact Complex.ext (h x) ((hb.im_star_dotProduct_mulVec_self _).trans
      (ha.im_star_dotProduct_mulVec_self x).symm)
  rw [← he, hm]

variable [DecidableEq ι] {φ : (ι → ℂ) → ℝ} {x : ι → ℂ}

/-- Complex Hessian with the conjugate index first. -/
@[expose] def hessian (φ : (ι → ℂ) → ℝ) (x : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun j i => dd i j (fun y => (φ y : ℂ)) x / 4

theorem hessian_hermitian (hφ : ContDiffAt ℝ 2 φ x) : (hessian φ x).IsHermitian :=
  isHermitian_of_potential (H := hessian φ) hφ (fun _ _ => rfl)

theorem levi_eq (hφ : ContDiffAt ℝ 2 φ x) (v : ι → ℂ) :
    levi φ x v = 4 * matrixLength (hessian φ x) v := by
  have he : 4 * (star v ⬝ᵥ (hessian φ x *ᵥ v)) =
      ∑ i, ∑ j, v i * star (v j) * dd i j (fun y => (φ y : ℂ)) x := by
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, hessian, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hr := congrArg Complex.re he
  rw [sum_dd_eq_levi hφ] at hr
  simpa only [matrixLength, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] using hr.symm

theorem hessian_unique {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (hφ : ContDiffAt ℝ 2 φ x)
    (h : ∀ v, levi φ x v = 4 * matrixLength A v) : A = hessian φ x :=
  ext_length ha (hessian_hermitian hφ) fun v =>
    mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) ((h v).symm.trans (levi_eq hφ v))

theorem hessian_posDef (hφ : ContDiffAt ℝ 2 φ x)
    (hp : ∀ v, v ≠ 0 → 0 < levi φ x v) : (hessian φ x).PosDef := by
  have hh := hessian_hermitian hφ
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hh, fun v hv => Complex.lt_def.mpr ?_⟩
  have h := hp v hv
  rw [levi_eq hφ, matrixLength] at h
  rw [Complex.zero_re, Complex.zero_im]
  exact ⟨by linarith, (hh.im_star_dotProduct_mulVec_self v).symm⟩

theorem hessian_continuousAt (hφ : ContDiffAt ℝ 2 φ x) : ContinuousAt (hessian φ) x := by
  have hf : ContDiffAt ℝ 2 (fun y => (φ y : ℂ)) x := Complex.ofRealCLM.contDiff.contDiffAt.comp x hφ
  apply continuousAt_pi.mpr
  intro j
  apply continuousAt_pi.mpr
  intro i
  have hd := contDiffAt_dzbar (m := 1) j hf (by decide)
  exact (contDiffAt_dz (m := 0) i hd (by decide)).continuousAt.div_const _

end UniformSkoda.Kahler
