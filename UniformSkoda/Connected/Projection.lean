module

public import UniformSkoda.Reduction.ComplexPoints
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-!
# Affine projections and specialized equations

We use the analytic topology on complex points throughout. An algebra
structure over a polynomial ring gives a projection to affine space.
Adjoining one more coordinate produces a hypersurface.
-/

public section
noncomputable section

open Polynomial
open UniformSkoda.Reduction

namespace UniformSkoda.Connected

variable {ι : Type} {A : Type} [CommRing A] [Algebra ℂ A]

/-- Evaluate the coefficients of the equation of a hypersurface. -/
@[expose] def specialize (P : Polynomial (MvPolynomial ι ℂ)) (x : ι → ℂ) : ℂ[X] :=
  P.map (MvPolynomial.eval x)

@[simp] theorem coeff_specialize (P : Polynomial (MvPolynomial ι ℂ)) (x : ι → ℂ) (i : ℕ) :
    (specialize P x).coeff i = MvPolynomial.eval x (P.coeff i) :=
  Polynomial.coeff_map _ _

theorem monic_specialize {P : Polynomial (MvPolynomial ι ℂ)} (h : P.Monic) (x : ι → ℂ) :
    (specialize P x).Monic := h.map _

variable [Algebra (MvPolynomial ι ℂ) A]

/-- Projection to the coordinates of the polynomial subring. -/
@[expose] def project (ι : Type) [Algebra (MvPolynomial ι ℂ) A] (p : ComplexPoint A) : ι → ℂ :=
  fun i => p (algebraMap (MvPolynomial ι ℂ) A (MvPolynomial.X i))

theorem continuous_project : Continuous (project ι : ComplexPoint A → ι → ℂ) :=
  continuous_pi fun _ => ComplexPoint.continuous_eval _

variable [IsScalarTower ℂ (MvPolynomial ι ℂ) A]

theorem restrict_project (p : ComplexPoint A) :
    ComplexPoint.restrict (MvPolynomial ι ℂ) p = MvPolynomial.aeval (project ι p) :=
  by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, ComplexPoint.restrict_apply]
    rfl

theorem eval_project (p : ComplexPoint A) (r : MvPolynomial ι ℂ) :
    MvPolynomial.eval (project ι p) r = p (algebraMap (MvPolynomial ι ℂ) A r) := by
  rw [← MvPolynomial.aeval_eq_eval, ← restrict_project]
  rfl

theorem specialize_eval (P : Polynomial (MvPolynomial ι ℂ)) (p : ComplexPoint A) (u : A) :
    (specialize P (project ι p)).eval (p u) = p (aeval u P) := by
  induction P using Polynomial.induction_on' with
  | add P Q h g =>
    simp only [specialize, Polynomial.map_add, eval_add] at h g ⊢
    rw [h, g, map_add, map_add]
  | monomial n c =>
    rw [specialize, map_monomial, eval_monomial, aeval_monomial, map_mul, map_pow, eval_project]

end UniformSkoda.Connected
