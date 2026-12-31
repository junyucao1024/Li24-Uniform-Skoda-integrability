module

public import UniformSkoda.Forms.Algebra
public import UniformSkoda.Forms.Exterior
import Mathlib.Tactic

/-!
# Evaluating algebraic forms on an ordered tangent frame

Li §1, (1). A complex point of an affine ring acts on the coefficient of
a differential form. Tangent vectors are complex derivations with values
in that point module. The universal properties of Kähler differentials
and of exterior powers turn evaluation into a semilinear map. Consequently
the determinant formula is independent of the chosen wedge expansion.
-/

public section
noncomputable section

namespace UniformSkoda

variable {S : Type*} [CommRing S] [Algebra ℂ S] {d : ℕ}

variable (x : S →ₐ[ℂ] ℂ) (v : Fin d → TangentDerivation x)

/-- Rows are indexed by functions and columns by tangent vectors, just
as for the analytic derivative matrix in `FormPatch.numerator_eq_det`. -/
theorem evalDifferential_wedge (u : Fin d → S) :
    evalDifferential x v (exteriorPower.ιMulti S d (fun i => KaehlerDifferential.D ℂ S (u i))) =
      (Matrix.of fun i j => v j (u i)).det := by
  let := x.toAlgebra
  change exteriorPower.alternatingMapLinearEquiv (tangentAlternating x v)
    (exteriorPower.ιMulti S d (fun i => KaehlerDifferential.D ℂ S (u i))) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change (Matrix.of fun i j =>
    (v j).liftKaehlerDifferential (KaehlerDifferential.D ℂ S (u i))).det = _
  simp only [Derivation.liftKaehlerDifferential_comp_D]

theorem evalDifferential_smul (a : S) (η : ⋀[S]^d Ω[S⁄ℂ]) :
    evalDifferential x v (a • η) = x a * evalDifferential x v η :=
  map_smulₛₗ (evalDifferential x v) a η

/-- Local generation at the point suffices for nonvanishing if one
coordinate minor is nonzero. The factor `b` allows denominators which
are units in the local ring at the point. -/
theorem evalDifferential_ne_zero_of_local {η : ⋀[S]^d Ω[S⁄ℂ]}
    (hη : ∀ ζ : ⋀[S]^d Ω[S⁄ℂ], ∃ a b : S, x b ≠ 0 ∧ b • ζ = a • η)
    (hv : ∃ u : Fin d → S, (Matrix.of fun j k => v k (u j)).det ≠ 0) :
    evalDifferential x v η ≠ 0 := by
  obtain ⟨u, hu⟩ := hv
  obtain ⟨a, b, hb, he⟩ := hη
    (exteriorPower.ιMulti S d (fun j => KaehlerDifferential.D ℂ S (u j)))
  intro h
  have H := congrArg (evalDifferential x v) he
  rw [evalDifferential_smul, evalDifferential_smul, evalDifferential_wedge, h, mul_zero] at H
  exact mul_ne_zero hb hu H

/-- A generator of top forms evaluates nontrivially on a full-rank
ordered tangent frame. -/
theorem evalDifferential_ne_zero {η : ⋀[S]^d Ω[S⁄ℂ]} (hη : Submodule.span S {η} = ⊤)
    (hv : ∃ u : Fin d → S, (Matrix.of fun j k => v k (u j)).det ≠ 0) :
    evalDifferential x v η ≠ 0 := by
  refine evalDifferential_ne_zero_of_local x v (fun ζ => ?_) hv
  have hm : ζ ∈ Submodule.span S {η} := hη.symm ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨a, 1, by simp, (one_smul S ζ).trans ha.symm⟩

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A] [Algebra A S]

omit [Algebra ℂ A] in
theorem eval_invSelf (t : A) [IsLocalization.Away t S] :
    x (IsLocalization.Away.invSelf t) = (x (algebraMap A S t))⁻¹ := by
  have h : x (algebraMap A S t) * x (IsLocalization.Away.invSelf t) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  exact (inv_eq_of_mul_eq_one_right h).symm

namespace AlgebraicPatch

variable (P : AlgebraicPatch R d) (t : A) [IsLocalization.Away t S] (ρ : R →ₐ[ℂ] A)

/-- Direct numerical evaluation of a patch by the determinant formula. -/
@[expose] def expression (x : S →ₐ[ℂ] ℂ) (v : Fin d → TangentDerivation x) : ℂ :=
  (∑ i, x (algebraMap A S (ρ (P.a i))) *
    (Matrix.of fun j l => v l (algebraMap A S (ρ (P.coord i j)))).det) /
    x (algebraMap A S t) ^ P.k

/-- Evaluating the element of the exterior power gives the ordinary
determinant formula with a single power of the evaluated parameter in
the denominator. -/
theorem eval_value (x : S →ₐ[ℂ] ℂ) (v : Fin d → TangentDerivation x) :
    evalDifferential x v (P.value t ρ) = P.expression t ρ x v := by
  rw [value, map_sum, expression, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalDifferential_smul, map_mul, map_pow, eval_invSelf x t,
    evalDifferential_wedge, div_eq_mul_inv, inv_pow]
  ac_rfl

/-- Changing the ambient lifts, the common denominator or the finite
wedge sum does not affect evaluation if the represented form agrees. -/
theorem expression_eq {Q : AlgebraicPatch R d} (he : P.value (S := S) t ρ = Q.value t ρ)
    (x : S →ₐ[ℂ] ℂ) (v : Fin d → TangentDerivation x) :
    P.expression t ρ x v = Q.expression t ρ x v := by
  rw [← P.eval_value, ← Q.eval_value, he]

end AlgebraicPatch
end UniformSkoda
