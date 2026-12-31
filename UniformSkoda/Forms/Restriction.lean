module

public import UniformSkoda.Forms.AlgebraEvaluation
import Mathlib.Tactic

/-!
# Restriction of algebraic forms

Given a morphism of complex algebras, take the exterior power of the
map of Kähler differentials. This is semilinear over the original
morphism. We compute it on exact wedges and on any finite patch
expression after inverting a regular function.
-/

public section
noncomputable section

namespace UniformSkoda

variable {S T V : Type*} [CommRing S] [CommRing T] [CommRing V]
  [Algebra ℂ S] [Algebra ℂ T] [Algebra ℂ V] {n : ℕ}

theorem pullForm_smul (φ : S →ₐ[ℂ] T) (a : S) (η : ⋀[S]^n Ω[S⁄ℂ]) :
    pullForm φ n (a • η) = φ a • pullForm φ n η :=
  map_smulₛₗ (pullForm φ n) a η

theorem pullForm_wedge (φ : S →ₐ[ℂ] T) (u : Fin n → S) :
    pullForm φ n (exteriorPower.ιMulti S n (fun i => KaehlerDifferential.D ℂ S (u i))) =
      exteriorPower.ιMulti T n (fun i => KaehlerDifferential.D ℂ T (φ (u i))) := by
  let := φ.toAlgebra
  have : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  change exteriorPower.alternatingMapLinearEquiv (mapWedge φ n)
    (exteriorPower.ιMulti S n (fun i => KaehlerDifferential.D ℂ S (u i))) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change exteriorPower.ιMulti T n (fun i => KaehlerDifferential.map ℂ ℂ S T
    (KaehlerDifferential.D ℂ S (u i))) = _
  simp only [KaehlerDifferential.map_D]
  rfl

/-- Exact wedges of regular functions generate algebraic differential forms. -/
theorem span_exact_wedges (S : Type*) [CommRing S] [Algebra ℂ S] (n : ℕ) :
    Submodule.span S (Set.range fun u : Fin n → S =>
      exteriorPower.ιMulti S n (fun i => KaehlerDifferential.D ℂ S (u i))) = ⊤ := by
  have hs := KaehlerDifferential.span_range_derivation ℂ S
  have hw := exteriorPower.ιMulti_span_of_span S n Ω[S⁄ℂ] hs
  refine top_unique (hw ▸ ?_)
  apply Submodule.span_mono
  rintro _ ⟨v, hv, rfl⟩
  choose u hu using fun i => hv (Set.mem_range_self i)
  exact ⟨u, congrArg (exteriorPower.ιMulti S n) (funext hu)⟩

theorem pullForm_id (η : ⋀[S]^n Ω[S⁄ℂ]) : pullForm (AlgHom.id ℂ S) n η = η := by
  have h : η ∈ (⊤ : Submodule S _) := Submodule.mem_top
  rw [← span_exact_wedges S n] at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, rfl⟩ := h
    exact pullForm_wedge _ u
  | zero => exact map_zero _
  | add _ _ _ _ h k => rw [map_add, h, k]
  | smul _ _ _ h => rw [pullForm_smul, h]; rfl

theorem pullForm_comp (φ : S →ₐ[ℂ] T) (ψ : T →ₐ[ℂ] V) (η : ⋀[S]^n Ω[S⁄ℂ]) :
    pullForm ψ n (pullForm φ n η) = pullForm (ψ.comp φ) n η := by
  have h : η ∈ (⊤ : Submodule S _) := Submodule.mem_top
  rw [← span_exact_wedges S n] at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u, rfl⟩ := h
    rw [pullForm_wedge, pullForm_wedge, pullForm_wedge]
    rfl
  | zero => rw [map_zero, map_zero, map_zero]
  | add _ _ _ _ h k => rw [map_add, map_add, map_add, h, k]
  | smul _ _ _ h => rw [pullForm_smul, pullForm_smul, pullForm_smul, h]; rfl


namespace AlgebraicPatch

variable {R R' A B : Type*} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  [Algebra ℂ R] [Algebra ℂ R'] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra A S] [Algebra B T]

/-- Apply a substitution to all numerator functions in a local expression. -/
@[expose] def map (P : AlgebraicPatch R n) (e : R →ₐ[ℂ] R') : AlgebraicPatch R' n where
  k := P.k
  r := P.r
  a := e ∘ P.a
  coord i := e ∘ P.coord i

theorem toFormPatch_map {Y : Type*} (P : AlgebraicPatch R n) (e : R →ₐ[ℂ] R')
    (ev : Y → R' →ₐ[ℂ] ℂ) (ev' : Y → R →ₐ[ℂ] ℂ)
    (h : ∀ y r, ev y (e r) = ev' y r) :
    (P.map e).toFormPatch ev = P.toFormPatch ev' := by
  simp only [map, toFormPatch, Function.comp_apply, h]

omit [Algebra ℂ A] [Algebra ℂ B] in
theorem map_invSelf (t : A) (u : B) [IsLocalization.Away t S] [IsLocalization.Away u T]
    (φ : S →ₐ[ℂ] T) (h : φ (algebraMap A S t) = algebraMap B T u) :
    φ (IsLocalization.Away.invSelf t) = IsLocalization.Away.invSelf u := by
  have h₁ : algebraMap B T u * φ (IsLocalization.Away.invSelf t) = 1 := by
    rw [← h, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  exact (IsLocalization.Away.algebraMap_isUnit (S := T) u).mul_left_cancel
    (h₁.trans (IsLocalization.Away.mul_invSelf u).symm)

/-- Pullback respects the numerator substitution and the power of the
denominator. Both localizations may have zero divisors. -/
theorem pull_value (P : AlgebraicPatch R n)
    (t : A) (u : B) [IsLocalization.Away t S] [IsLocalization.Away u T]
    (ρ : R →ₐ[ℂ] A) (σ : R' →ₐ[ℂ] B) (e : R →ₐ[ℂ] R') (φ : S →ₐ[ℂ] T)
    (ht : φ (algebraMap A S t) = algebraMap B T u)
    (he : ∀ r, φ (algebraMap A S (ρ r)) = algebraMap B T (σ (e r))) :
    pullForm φ n (P.value t ρ) = (P.map e).value u σ := by
  rw [value, map_sum, value]
  simp only [pullForm_smul, map_mul, map_pow, map_invSelf t u φ ht, he,
    pullForm_wedge, map, Function.comp_apply]
  rfl

end AlgebraicPatch
end UniformSkoda
