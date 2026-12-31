module

public import UniformSkoda.Kahler.LeviMatrix

/-!
# Hermitian coefficients in adapted coordinates

The sum of the two index sets parametrizes the ambient basis. Its
complex-linear identification with the product coordinate space
preserves the real Levi form.
-/

public section
noncomputable section

open Matrix UniformSkoda.TestFunction
open scoped ContDiff ComplexOrder

namespace UniformSkoda.Kahler

variable {p q : ℕ}

/-- List branch and transverse variables in one indexed vector. -/
@[expose] def coordinates : Ambient p q ≃L[ℂ] (Option (Fin p) ⊕ Fin q → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := coords
      invFun := fun v => (v ∘ Sum.inl, v ∘ Sum.inr)
      left_inv := fun _ => rfl
      right_inv := fun v => funext fun i => by cases i <;> rfl
      map_add' := coords.map_add
      map_smul' := coords.map_smul }

variable {φ ψ : Ambient p q → ℝ} {x : Ambient p q}

theorem smooth_transport (h : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 2 (φ ∘ coordinates.symm) (coordinates x) := by
  have h' : ContDiffAt ℝ 2 φ (coordinates.symm (coordinates x)) := h
  exact h'.comp _ ((coordinates.symm.contDiff (𝕜 := ℂ)).restrict_scalars ℝ).contDiffAt

/-- Coordinate matrix of one smooth real potential. -/
@[expose] def gram (φ : Ambient p q → ℝ) (x : Ambient p q) :
    Matrix (Option (Fin p) ⊕ Fin q) (Option (Fin p) ⊕ Fin q) ℂ :=
  hessian (φ ∘ coordinates.symm) (coordinates x)

theorem gram_length (h : ContDiffAt ℝ 2 φ x) (v : Ambient p q) :
    levi φ x v = 4 * matrixLength (gram φ x) (coords v) := by
  have he := levi_comp (smooth_transport h)
    (show ContDiffAt ℂ 2 coordinates x from coordinates.contDiff.contDiffAt) v
  rw [levi_eq (smooth_transport h), coordinates.fderiv] at he
  exact he

theorem gram_positive (h : ContDiffAt ℝ 2 φ x)
    (hp : ∀ v, v ≠ 0 → 0 < levi φ x v) : (gram φ x).PosDef := by
  refine hessian_posDef (smooth_transport h) ?_
  intro y hy
  obtain ⟨v, rfl⟩ := coordinates.surjective y
  have hv : v ≠ 0 := fun he => hy (by rw [he, map_zero])
  rw [levi_eq (smooth_transport h)]
  exact (hp v hv).trans_eq (gram_length h v)

theorem gram_continuousAt (h : ContDiffAt ℝ 2 φ x) : ContinuousAt (gram φ) x :=
  (hessian_continuousAt (smooth_transport h)).comp coordinates.continuousAt

theorem gram_ext (h : ContDiffAt ℝ 2 φ x) (h' : ContDiffAt ℝ 2 ψ x)
    (he : ∀ v, levi φ x v = levi ψ x v) : gram φ x = gram ψ x := by
  apply ext_length (hessian_hermitian (smooth_transport h))
    (hessian_hermitian (smooth_transport h'))
  intro y
  obtain ⟨v, rfl⟩ := coordinates.surjective y
  exact mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
    (((gram_length h v).symm.trans (he v)).trans (gram_length h' v))

theorem pairing_change {p' q' : ℕ}
    {A : Matrix (Option (Fin p) ⊕ Fin q) (Option (Fin p) ⊕ Fin q) ℂ}
    {B : Matrix (Option (Fin p') ⊕ Fin q') (Option (Fin p') ⊕ Fin q') ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (L : Ambient p q →L[ℂ] Ambient p' q')
    (he : ∀ v, matrixLength B (coords (L v)) = matrixLength A (coords v))
    (v u : Ambient p q) :
    star (coords (L v)) ⬝ᵥ (B *ᵥ coords (L u)) = star (coords v) ⬝ᵥ (A *ᵥ coords u) := by
  let M := coords.comp (L.toLinearMap.comp coordinates.symm.toLinearEquiv.toLinearMap)
  refine pairing_of_length ha hb M ?_ (coords v) (coords u)
  intro z
  obtain ⟨w, rfl⟩ := coordinates.surjective z
  exact he w

end UniformSkoda.Kahler
