module

public import UniformSkoda.Forms.Restriction
import Mathlib.Tactic

/-!
# Naturality of evaluation at a complex point

Li §1, (1)–(2). For a complex algebra map, a tangent derivation at a
point of the target restricts to a tangent derivation on the source.
Evaluating an algebraic form on these restricted tangent vectors gives
the same complex number as evaluating the pulled-back form. We also
allow a separately specified point and tangent frame, using agreement
on regular functions to compare dependent point modules.
-/

public section

noncomputable section

namespace UniformSkoda

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T] {n : ℕ}

/-- Restrict a point derivation along a morphism of complex algebras. -/
@[expose] def TangentDerivation.pullback {x : T →ₐ[ℂ] ℂ} (v : TangentDerivation x)
    (φ : S →ₐ[ℂ] T) : TangentDerivation (x.comp φ) := by
  letI := x.toAlgebra
  letI := (x.comp φ).toAlgebra
  refine Derivation.mk' (v.toLinearMap.comp φ.toLinearMap) ?_
  intro a b
  change v (φ (a * b)) = φ a • v (φ b) + φ b • v (φ a)
  rw [map_mul, Derivation.leibniz]

@[simp] theorem TangentDerivation.pullback_apply {x : T →ₐ[ℂ] ℂ} (v : TangentDerivation x)
    (φ : S →ₐ[ℂ] T) (a : S) : v.pullback φ a = v (φ a) := rfl

/-- Naturality under agreement of the point evaluations and of their
directional derivatives on all elements of the source ring. -/
theorem evalDifferential_pullForm_of_eq (φ : S →ₐ[ℂ] T)
    (x : T →ₐ[ℂ] ℂ) (v : Fin n → TangentDerivation x)
    (y : S →ₐ[ℂ] ℂ) (u : Fin n → TangentDerivation y)
    (hx : ∀ a, y a = x (φ a)) (hu : ∀ i a, u i a = v i (φ a))
    (η : ⋀[S]^n Ω[S⁄ℂ]) :
    evalDifferential y u η = evalDifferential x v (pullForm φ n η) := by
  have h : η ∈ (⊤ : Submodule S _) := Submodule.mem_top
  rw [← span_exact_wedges S n] at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, rfl⟩ := h
    rw [evalDifferential_wedge, pullForm_wedge, evalDifferential_wedge]
    simp only [hu]
  | zero => rw [map_zero, map_zero, map_zero]
  | add _ _ _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | smul a η _ h =>
    rw [evalDifferential_smul, pullForm_smul, evalDifferential_smul, hx, h]

/-- Restricting the frame or pulling back the form gives the same
evaluation in every exterior degree. -/
theorem evalDifferential_pullForm (φ : S →ₐ[ℂ] T)
    (x : T →ₐ[ℂ] ℂ) (v : Fin n → TangentDerivation x) (η : ⋀[S]^n Ω[S⁄ℂ]) :
    evalDifferential (x.comp φ) (fun i => (v i).pullback φ) η =
      evalDifferential x v (pullForm φ n η) :=
  evalDifferential_pullForm_of_eq φ x v (x.comp φ) (fun i => (v i).pullback φ)
    (fun _ => rfl) (fun _ _ => rfl) η

end UniformSkoda
