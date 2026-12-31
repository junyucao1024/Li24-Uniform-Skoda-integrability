module

public import UniformSkoda.TestFunction.Background

/-!
# Pullback determinants of Hermitian matrices

The Hermitian volume on a smooth fibre has local density proportional
to the determinant of the Gram matrix on the graph. This file proves
the density transformation directly from the change of tangent vectors.
-/

public section
noncomputable section

open Matrix
open scoped ComplexOrder

namespace UniformSkoda.TestFunction

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}

/-- Gram matrix on the images of the independent coordinate vectors. -/
@[expose] def pullGram (G : Matrix ι ι ℂ) (L : (Fin n → ℂ) →ₗ[ℂ] (ι → ℂ)) :
    Matrix (Fin n) (Fin n) ℂ :=
  (LinearMap.toMatrix' L)ᴴ * G * LinearMap.toMatrix' L

theorem pullGram_apply (G : Matrix ι ι ℂ) (L : (Fin n → ℂ) →ₗ[ℂ] (ι → ℂ))
    (i j : Fin n) :
    pullGram G L i j = star (L (Pi.single i 1)) ⬝ᵥ (G *ᵥ L (Pi.single j 1)) := by
  rw [pullGram, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix'_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply]

theorem pullGram_posDef {G : Matrix ι ι ℂ} {L : (Fin n → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (hG : G.PosDef) (hL : Function.Injective L) : (pullGram G L).PosDef := by
  apply hG.conjTranspose_mul_mul_same
  simpa only [Function.Injective, LinearMap.toMatrix'_mulVec] using hL

theorem continuous_pullGram {K : Type*} [TopologicalSpace K] {G : K → Matrix ι ι ℂ}
    {L : K → (Fin n → ℂ) →ₗ[ℂ] (ι → ℂ)} (hG : Continuous G)
    (hL : ∀ v, Continuous fun z => L z v) :
    Continuous fun z => pullGram (G z) (L z) := by
  apply continuous_matrix
  intro i j
  simp only [pullGram_apply]
  exact (hL _).star.dotProduct (hG.matrix_mulVec (hL _))

/-- The real density changes by the squared absolute complex determinant. -/
theorem pullGram_change {G : Matrix ι ι ℂ} {H : Matrix κ κ ℂ}
    {L : (Fin n → ℂ) →ₗ[ℂ] (ι → ℂ)} {R : (Fin n → ℂ) →ₗ[ℂ] (κ → ℂ)}
    {M : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)}
    (h : ∀ v u, star (R (M v)) ⬝ᵥ (H *ᵥ R (M u)) = star (L v) ⬝ᵥ (G *ᵥ L u)) :
    (pullGram G L).det.re = (pullGram H R).det.re * ‖LinearMap.det M‖ ^ 2 := by
  have he : pullGram G L = pullGram H (R.comp M) := by
    ext i j
    rw [pullGram_apply, pullGram_apply]
    exact (h _ _).symm
  have he' : pullGram H (R.comp M) =
      (LinearMap.toMatrix' M)ᴴ * pullGram H R * LinearMap.toMatrix' M := by
    simp only [pullGram, LinearMap.toMatrix'_comp, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [he, he', Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    LinearMap.det_toMatrix', mul_comm (star _), mul_assoc, ← starRingEnd_apply,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

end UniformSkoda.TestFunction
