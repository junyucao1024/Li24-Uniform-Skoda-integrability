module

public import UniformSkoda.TestFunction.Metric
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-!
# Positive Hermitian matrices in local coordinates

A positive definite Hermitian matrix on the coordinate vector space
gives an inner product. Transporting it through an orthonormal basis
gives the linear embedding used in the frame estimates.
-/

public section
noncomputable section

open Matrix InnerProductSpace
open scoped ComplexOrder

namespace UniformSkoda.TestFunction

variable {ι : Type*} [Fintype ι]

/-- The Hermitian squared length associated to a matrix in coordinates. -/
@[expose] def matrixLength (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

private theorem matrix_embedding {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    ∃ (d : ℕ) (L : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)),
      Function.Injective L ∧ ∀ v, matrixLength A v = ‖L v‖ ^ 2 := by
  let G := A.toNormedAddCommGroup hA
  let H := G.toSeminormedAddCommGroup
  let ip := A.toInnerProductSpace hA.posSemidef
  let b := stdOrthonormalBasis ℂ (ι → ℂ)
  refine ⟨_, b.repr.toLinearEquiv.toLinearMap, b.repr.injective, ?_⟩
  intro v
  change matrixLength A v = ‖b.repr v‖ ^ 2
  rw [b.repr.norm_map, norm_sq_eq_re_inner (𝕜 := ℂ), matrixLength, dotProduct_comm]
  rfl

/-- Positive definite Hermitian matrices give Hermitian squared lengths. -/
theorem isHermitian_matrixLength {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    IsHermitian (matrixLength A) :=
  matrix_embedding hA

/-- Continuity is checked entry by entry, without choosing
orthonormal bases continuously. -/
theorem continuous_matrixLength {K : Type*} [TopologicalSpace K]
    (A : K → Matrix ι ι ℂ) (h : ∀ i j, Continuous fun k => A k i j) :
    Continuous (Function.uncurry (fun k => matrixLength (A k))) := by
  change Continuous (fun p : K × (ι → ℂ) => matrixLength (A p.1) p.2)
  simp only [matrixLength, Matrix.mulVec, dotProduct, Pi.star_apply]
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Pull a positive definite matrix back by an arbitrary injective
complex-linear system of coordinates. -/
theorem isHermitian_matrixLength_comp {A : Matrix ι ι ℂ} (hA : A.PosDef)
    (L : E →ₗ[ℂ] (ι → ℂ)) (hi : Function.Injective L) :
    IsHermitian (matrixLength A ∘ L) := by
  obtain ⟨d, f, hf, he⟩ := matrix_embedding hA
  exact ⟨d, f.comp L, hf.comp hi, fun v => he (L v)⟩

end UniformSkoda.TestFunction
