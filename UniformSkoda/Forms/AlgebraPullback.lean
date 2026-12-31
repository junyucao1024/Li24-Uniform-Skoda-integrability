module

public import UniformSkoda.Forms.AlgebraEvaluation
import Mathlib.Tactic

/-!
# Analytic pullbacks of algebraic differential forms

Li §1, (1), and §3.1. Differentiating complex points in a coordinate
direction defines a derivation at the given point. On a principal open,
differentiability of ambient regular functions suffices for every element
of the localization. In these tangent directions the algebraic evaluation
is exactly the analytic coefficient used in the graph and volume formulas.
-/

public section
noncomputable section

open Set Filter Topology

namespace UniformSkoda

variable {S : Type*} [CommRing S] [Algebra ℂ S]

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {w : E}
    (e : E → S →ₐ[ℂ] ℂ) (hd : ∀ a, DifferentiableAt ℂ (fun z => e z a) w)

/-- Differentiating a family of complex points along a tangent vector. -/
def pointDerivative (v : E) : TangentDerivation (e w) := by
  letI := (e w).toAlgebra
  let L : S →ₗ[ℂ] ℂ :=
    { toFun := fun a => fderiv ℂ (fun z => e z a) w v
      map_add' := fun a b => by
        simp only [map_add, fderiv_fun_add (hd a) (hd b)]
        rfl
      map_smul' := fun c a => by
        simp only [map_smul, smul_eq_mul, fderiv_const_mul (hd a), RingHom.id_apply]
        rfl }
  refine Derivation.mk' L ?_
  intro a b
  change fderiv ℂ (fun z => e z (a * b)) w v =
    e w a * fderiv ℂ (fun z => e z b) w v + e w b * fderiv ℂ (fun z => e z a) w v
  simp only [map_mul, fderiv_fun_mul (hd a) (hd b)]
  rfl

theorem pointDerivative_apply (v : E) (a : S) :
    pointDerivative e hd v a = fderiv ℂ (fun z => e z a) w v := by rfl

end Derivative

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A] [Algebra A S]
  {Y : Type*} {p q d : ℕ}

omit [Algebra ℂ A] in
/-- At a point of a principal open, values of all fractions are
differentiable as soon as the unlocalized functions are. -/
theorem differentiableAt_localized_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t : A) [IsLocalization.Away t S] (e : E → S →ₐ[ℂ] ℂ) {w : E}
    (hd : ∀ a, DifferentiableAt ℂ (fun z => e z (algebraMap A S a)) w) (b : S) :
    DifferentiableAt ℂ (fun z => e z b) w := by
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj t b
  have hn : e w (algebraMap A S t) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := S) t).map (e w)).ne_zero
  refine ((hd a).mul (((hd t).pow k).inv (pow_ne_zero _ hn))).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun z => ?_
  change e z b = e z (algebraMap A S a) * (e z (algebraMap A S t) ^ k)⁻¹
  rw [← ha, map_mul, map_pow, mul_assoc, mul_inv_cancel₀, mul_one]
  exact pow_ne_zero _ ((IsLocalization.Away.algebraMap_isUnit (S := S) t).map (e z)).ne_zero

/-- The iterated quotient and localization may have no global choice of
points above the ambient space. A lift near the parameter of evaluation
is enough to construct the tangent frame. -/
theorem exists_tangentFrame (h : p + q + 1 = d) (t : A) [IsLocalization.Away t S]
    (ρ : R →ₐ[ℂ] A) (hρ : Function.Surjective ρ)
    (ev : Y → R →ₐ[ℂ] ℂ) (f : Ambient p q → Y) {w : Ambient p q}
    (hd : ∀ r, DifferentiableAt ℂ (fun z => ev (f z) r) w)
    (hp : ∀ᶠ z in 𝓝 w, ∃ x : S →ₐ[ℂ] ℂ, ∀ r, x (algebraMap A S (ρ r)) = ev (f z) r) :
    ∃ (x : S →ₐ[ℂ] ℂ) (v : Fin d → TangentDerivation x),
      (∀ r, x (algebraMap A S (ρ r)) = ev (f w) r) ∧
      ∀ r k, v k (algebraMap A S (ρ r)) =
        fderiv ℂ (fun z => ev (f z) r) w (ambientBasis h k) := by
  classical
  obtain ⟨x₀, _⟩ := hp.self_of_nhds
  obtain ⟨U, hU, ho, hw⟩ := eventually_nhds_iff.mp hp
  let e (z : Ambient p q) := if hz : z ∈ U then (hU z hz).choose else x₀
  have he (r : R) : (fun z => e z (algebraMap A S (ρ r))) =ᶠ[𝓝 w] fun z => ev (f z) r := by
    filter_upwards [ho.eventually_mem hw] with z hz
    rw [show e z = (hU z hz).choose from dite_eq_left hz]
    exact (hU z hz).choose_spec r
  have ha (a : A) : DifferentiableAt ℂ (fun z => e z (algebraMap A S a)) w := by
    obtain ⟨r, rfl⟩ := hρ a
    exact (hd r).congr_of_eventuallyEq (he r)
  let v := fun i => pointDerivative e (differentiableAt_localized_point t e ha) (ambientBasis h i)
  refine ⟨e w, v, fun r => (he r).eq_of_nhds, fun r k => ?_⟩
  exact congrArg (fun L : Ambient p q →L[ℂ] ℂ => L (ambientBasis h k)) (he r).fderiv_eq

/-- The analytic pullback coefficient is the algebraic evaluation,
including the denominator and the order of all tangent directions. -/
theorem AlgebraicPatch.coefficient_eq_eval (P : AlgebraicPatch R d)
    (h : p + q + 1 = d) (t : A) [IsLocalization.Away t S] (ρ : R →ₐ[ℂ] A)
    (ev : Y → R →ₐ[ℂ] ℂ) (T : Y → ℂ) (f : Ambient p q → Y) {w : Ambient p q}
    (hd : ∀ r, DifferentiableAt ℂ (fun z => ev (f z) r) w)
    (x : S →ₐ[ℂ] ℂ) (v : Fin d → TangentDerivation x)
    (hx : ∀ r, x (algebraMap A S (ρ r)) = ev (f w) r)
    (hv : ∀ r k, v k (algebraMap A S (ρ r)) =
      fderiv ℂ (fun z => ev (f z) r) w (ambientBasis h k))
    (ht : x (algebraMap A S t) = T (f w)) :
    (P.toFormPatch ev).coefficient T h f w = evalDifferential x v (P.value t ρ) := by
  rw [FormPatch.coefficient, FormPatch.numerator_eq_det, P.eval_value t ρ x v, expression, ht]
  simp only [toFormPatch, hx, hv]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ext j k
  change fderiv ℂ (fun z l => ev (f z) (P.coord i l)) w (ambientBasis h k) j = _
  rw [fderiv_pi (φ := fun l z => ev (f z) (P.coord i l)) (fun l => hd _)]
  rfl

end UniformSkoda
