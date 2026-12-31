module

public import UniformSkoda.LogDomain
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Pulling back a meromorphic top form

Li §1, (1)–(2), and §3.1. A patch for the total-space form is a finite
sum of wedges of exact differentials, divided by a fixed power of the base
parameter. The coordinate order starts with the dependent variable, so that
solving for it in the relative form introduces no permutation sign.

The numerator extends analytically through the central fibre whenever its
coefficient functions and coordinates do. Its transformation law involves
the complex determinant of the full change of variables.
-/

public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace UniformSkoda

variable {p q p' q' d : ℕ}

/-- Number the dependent coordinate first, then the independent divisorial
coordinates in increasing order, followed by the transverse coordinates. -/
@[expose] def ambientIndex (h : p + q + 1 = d) : Option (Fin p) ⊕ Fin q ≃ Fin d :=
  ((Equiv.sumCongr (finSuccEquiv p).symm (Equiv.refl (Fin q))).trans finSumFinEquiv).trans
    (finCongr ((Nat.add_right_comm p 1 q).trans h))

/-- The ordered standard coordinate frame in the adapted polydisc. -/
@[expose] def ambientBasis (h : p + q + 1 = d) : Module.Basis (Fin d) ℂ (Ambient p q) :=
  ((Pi.basisFun ℂ (Option (Fin p))).prod (Pi.basisFun ℂ (Fin q))).reindex (ambientIndex h)

theorem ambientBasis_inl (h : p + q + 1 = d) (i : Option (Fin p)) :
    ambientBasis h (ambientIndex h (.inl i)) = (Pi.single i 1, 0) := by
  simp [ambientBasis, Module.Basis.prod_apply]

theorem ambientBasis_inr (h : p + q + 1 = d) (i : Fin q) :
    ambientBasis h (ambientIndex h (.inr i)) = (0, Pi.single i 1) := by
  simp [ambientBasis, Module.Basis.prod_apply]

theorem ambientBasis_zero (h : p + q + 1 = d) :
    ambientBasis h ⟨0, by omega⟩ = (Pi.single none 1, 0) := by
  have he : ambientIndex h (.inl none) = ⟨0, by omega⟩ := by
    ext
    simp [ambientIndex]
  rw [← he, ambientBasis_inl]

/-- A local expression for a meromorphic top form in complex dimension
`d`, with poles allowed on the central fibre. -/
structure FormPatch (Y : Type*) (d : ℕ) where
  /-- A common denominator is the `k`-th power of the base parameter. -/
  k : ℕ
  /-- Number of terms in the finite sum. -/
  r : ℕ
  /-- Coefficients after clearing the common denominator. -/
  a : Fin r → Y → ℂ
  /-- The `d` functions whose ordered differentials are wedged in each term. -/
  coord : Fin r → Y → Fin d → ℂ

namespace FormPatch

variable {Y : Type*} (P : FormPatch Y d)

/-- Evaluate the pullback of the numerator on the ordered standard frame. -/
@[expose] def numerator (h : p + q + 1 = d) (f : Ambient p q → Y) (w : Ambient p q) : ℂ :=
  ∑ i, P.a i (f w) * (LinearMap.toMatrix (ambientBasis h) (Pi.basisFun ℂ (Fin d))
    (fderiv ℂ (P.coord i ∘ f) w).toLinearMap).det

/-- The coefficient of the pulled-back total-space form. This quotient
represents the meromorphic form wherever the denominator is nonzero. -/
@[expose] def coefficient (t : Y → ℂ) (h : p + q + 1 = d) (f : Ambient p q → Y)
    (w : Ambient p q) : ℂ :=
  P.numerator h f w / t (f w) ^ P.k

/-- In the Jacobian matrix, the `j`-th column is the directional derivative
in the `j`-th vector of the ordered frame. -/
theorem numerator_eq_det (h : p + q + 1 = d) (f : Ambient p q → Y) (w : Ambient p q) :
    P.numerator h f w = ∑ i, P.a i (f w) *
      (Matrix.of fun k j => fderiv ℂ (P.coord i ∘ f) w (ambientBasis h j) k).det := by
  refine Finset.sum_congr rfl fun i _ => congrArg (P.a i (f w) * ·) (congrArg Matrix.det ?_)
  ext k j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
  rfl

private theorem analyticAt_jacobian (h : p + q + 1 = d) {g : Ambient p q → Fin d → ℂ}
    {w : Ambient p q} (hg : AnalyticAt ℂ g w) :
    AnalyticAt ℂ (fun z => (LinearMap.toMatrix (ambientBasis h) (Pi.basisFun ℂ (Fin d))
      (fderiv ℂ g z).toLinearMap).det) w := by
  simp only [Matrix.det_apply', LinearMap.toMatrix_apply, Pi.basisFun_repr]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
    (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  let L := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) (σ i)).comp
    (ContinuousLinearMap.apply ℂ (Fin d → ℂ) (ambientBasis h i))
  exact (L.analyticAt _).comp hg.fderiv

/-- Analytic extension of the numerator across the coordinate divisors. -/
theorem analyticOnNhd_numerator (h : p + q + 1 = d) (f : Ambient p q → Y)
    {U : Set (Ambient p q)} (ha : ∀ i, AnalyticOnNhd ℂ (P.a i ∘ f) U)
    (hc : ∀ i, AnalyticOnNhd ℂ (P.coord i ∘ f) U) :
    AnalyticOnNhd ℂ (P.numerator h f) U := by
  intro w hw
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (ha i w hw).fun_mul (analyticAt_jacobian h (hc i w hw))

/-- The coefficients need only be complex differentiable when the wedge
coordinates come from analytic maps on an open chart. -/
theorem differentiableOn_numerator (h : p + q + 1 = d) (f : Ambient p q → Y)
    {U : Set (Ambient p q)} (hU : IsOpen U)
    (ha : ∀ i, DifferentiableOn ℂ (P.a i ∘ f) U)
    (hc : ∀ i, ContDiffOn ℂ ω (P.coord i ∘ f) U) :
    DifferentiableOn ℂ (P.numerator h f) U := by
  unfold numerator
  refine DifferentiableOn.fun_sum fun i _ => (ha i).fun_mul ?_
  intro w hw
  exact (analyticAt_jacobian h ((hc i).contDiffAt (hU.mem_nhds hw)).analyticAt).differentiableAt
    |>.differentiableWithinAt

/-- Numerators depend only on the germ of the parametrization. -/
theorem numerator_congr (h : p + q + 1 = d) {f g : Ambient p q → Y} {w : Ambient p q}
    (he : f =ᶠ[𝓝 w] g) : P.numerator h f w = P.numerator h g w := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he.eq_of_nhds, (he.fun_comp (P.coord i)).fderiv_eq]

theorem coefficient_congr (t : Y → ℂ) (h : p + q + 1 = d) {f g : Ambient p q → Y}
    {w : Ambient p q} (he : f =ᶠ[𝓝 w] g) :
    P.coefficient t h f w = P.coefficient t h g w := by
  rw [coefficient, coefficient, P.numerator_congr h he, he.eq_of_nhds]

/-- Full change of variables, allowing a different number of divisorial
coordinates in the two charts. -/
theorem numerator_comp_of_eq_dim (h : p + q + 1 = d) (f : Ambient p q → Y)
    (h' : p' + q' + 1 = d) {g : Ambient p' q' → Ambient p q} {w : Ambient p' q'}
    (hc : ∀ i, DifferentiableAt ℂ (P.coord i ∘ f) (g w)) (hg : DifferentiableAt ℂ g w) :
    P.numerator h' (f ∘ g) w = P.numerator h f (g w) *
      (LinearMap.toMatrix (ambientBasis h') (ambientBasis h) (fderiv ℂ g w).toLinearMap).det := by
  rw [numerator, numerator, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Function.comp_assoc, fderiv_comp w (hc i) hg, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.toMatrix_comp _ (ambientBasis h), Matrix.det_mul, mul_assoc]
  rfl

theorem numerator_comp (h : p + q + 1 = d) (f : Ambient p q → Y)
    {g : Ambient p q → Ambient p q} {w : Ambient p q}
    (hc : ∀ i, DifferentiableAt ℂ (P.coord i ∘ f) (g w)) (hg : DifferentiableAt ℂ g w) :
    P.numerator h (f ∘ g) w = P.numerator h f (g w) * (fderiv ℂ g w).det := by
  rw [P.numerator_comp_of_eq_dim h f h hc hg, LinearMap.det_toMatrix]

theorem coefficient_comp_of_eq_dim (t : Y → ℂ) (h : p + q + 1 = d) (f : Ambient p q → Y)
    (h' : p' + q' + 1 = d) {g : Ambient p' q' → Ambient p q} {w : Ambient p' q'}
    (hc : ∀ i, DifferentiableAt ℂ (P.coord i ∘ f) (g w)) (hg : DifferentiableAt ℂ g w) :
    P.coefficient t h' (f ∘ g) w = P.coefficient t h f (g w) *
      (LinearMap.toMatrix (ambientBasis h') (ambientBasis h) (fderiv ℂ g w).toLinearMap).det := by
  rw [coefficient, coefficient, P.numerator_comp_of_eq_dim h f h' hc hg, div_mul_eq_mul_div]
  rfl

/-- For the same coordinate splitting, the Jacobian is the intrinsic
determinant of the Fréchet derivative. -/
theorem coefficient_comp (t : Y → ℂ) (h : p + q + 1 = d) (f : Ambient p q → Y)
    {g : Ambient p q → Ambient p q} {w : Ambient p q}
    (hc : ∀ i, DifferentiableAt ℂ (P.coord i ∘ f) (g w)) (hg : DifferentiableAt ℂ g w) :
    P.coefficient t h (f ∘ g) w = P.coefficient t h f (g w) * (fderiv ℂ g w).det := by
  rw [P.coefficient_comp_of_eq_dim t h f h hc hg, LinearMap.det_toMatrix]

end FormPatch
end UniformSkoda
