module

public import UniformSkoda.Reduction.Charts

/-!
# Polynomial coordinates on complex points

Taking a polynomial extension adds independent complex coordinates. We
prove this on the actual algebra homomorphisms and show that all regular
functions remain holomorphic in the resulting charts.
-/

public section

open Filter Set MvPolynomial
open scoped Topology

namespace UniformSkoda.Reduction.ComplexPoint

variable {R : Type*} [CommRing R] [Algebra ℂ R] {ι : Type*}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Evaluation above a complex point is complex linear. -/
theorem eval₂Hom_smul (p : ComplexPoint R) (z : ι → ℂ) (c : ℂ) (f : MvPolynomial ι R) :
    eval₂Hom p.toRingHom z (c • f) = c • eval₂Hom p.toRingHom z f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_apply, eval₂Hom_C]
  exact congrArg (· * _) (p.commutes c)

/-- A point of the base and values of the variables determine a point of
the polynomial extension. -/
noncomputable def polynomialPoint (p : ComplexPoint R) (z : ι → ℂ) :
    ComplexPoint (MvPolynomial ι R) :=
  AlgHom.mk' (eval₂Hom p.toRingHom z) (eval₂Hom_smul p z)

theorem polynomialPoint_eval (p : ComplexPoint R) (z : ι → ℂ) (f : MvPolynomial ι R) :
    polynomialPoint p z f = MvPolynomial.eval₂ p.toRingHom z f := by rfl

@[simp]
theorem polynomialPoint_C (p : ComplexPoint R) (z : ι → ℂ) (r : R) :
    polynomialPoint p z (C r) = p r := eval₂Hom_C p.toRingHom z r

@[simp]
theorem polynomialPoint_X (p : ComplexPoint R) (z : ι → ℂ) (i : ι) :
    polynomialPoint p z (X i) = z i := eval₂Hom_X' _ _ i

@[simp]
theorem restrict_polynomialPoint (p : ComplexPoint R) (z : ι → ℂ) :
    restrict R (polynomialPoint p z) = p := by
  ext r
  rw [restrict_apply, MvPolynomial.algebraMap_eq, polynomialPoint_C]

theorem polynomial_ext {p q : ComplexPoint (MvPolynomial ι R)}
    (h : restrict R p = restrict R q) (he : ∀ i, p (X i) = q (X i)) : p = q := by
  have ht : p.toRingHom = q.toRingHom :=
    MvPolynomial.ringHom_ext (fun r => DFunLike.congr_fun h r) he
  exact AlgHom.ext fun r => DFunLike.congr_fun ht r

@[simp]
theorem polynomialPoint_restrict (p : ComplexPoint (MvPolynomial ι R)) :
    polynomialPoint (restrict R p) (fun i => p (X i)) = p :=
  polynomial_ext (restrict_polynomialPoint _ _) (polynomialPoint_X _ _)

theorem HolomorphicAt.polynomialPoint {a : E → ComplexPoint R} {x : E} {v : E → ι → ℂ}
    (ha : HolomorphicAt a x) (hv : ∀ i, AnalyticAt ℂ (fun z => v z i) x) :
    HolomorphicAt (fun z => ComplexPoint.polynomialPoint (a z) (v z)) x := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp only [polynomialPoint_C]
    exact ha r
  | add f g hf hg =>
    simp only [map_add]
    exact hf.fun_add hg
  | mul_X f i hf =>
    simp only [map_mul, polynomialPoint_X]
    exact hf.fun_mul (hv i)

theorem analyticAt_proj [Fintype ι] (i : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (fun z : ι → ℂ => z i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt x

/-- Evaluation of a polynomial in independent complex variables gives a
global analytic coordinate extension of any affine complex chart. -/
theorem exists_polynomial_chart (ι : Type*) [Fintype ι]
    (a : OpenPartialHomeomorph E (ComplexPoint R))
    (ha : ∀ z ∈ a.source, HolomorphicAt (a : E → ComplexPoint R) z) :
    ∃ e : OpenPartialHomeomorph (E × (ι → ℂ)) (ComplexPoint (MvPolynomial ι R)),
      e.source = {z | z.1 ∈ a.source} ∧ e.target = {q | restrict R q ∈ a.target} ∧
      (∀ z, e z = polynomialPoint (a z.1) z.2) ∧
      (∀ q, e.symm q = (a.symm (restrict R q), fun i => q (X i))) ∧
      ∀ z ∈ e.source, HolomorphicAt (e : E × (ι → ℂ) → ComplexPoint (MvPolynomial ι R)) z := by
  let b : E × (ι → ℂ) → ComplexPoint (MvPolynomial ι R) :=
    fun z => polynomialPoint (a z.1) z.2
  let g : ComplexPoint (MvPolynomial ι R) → E × (ι → ℂ) :=
    fun q => (a.symm (restrict R q), fun i => q (X i))
  have hb (z : E × (ι → ℂ)) (hz : z.1 ∈ a.source) : HolomorphicAt b z := by
    have h : HolomorphicAt (fun w : E × (ι → ℂ) => a w.1) z := fun r =>
      (ha z.1 hz r).comp_of_eq (analyticAt_fst (p := z)) rfl
    exact h.polynomialPoint fun i => (analyticAt_proj i z.2).comp_of_eq
      (analyticAt_snd (p := z)) rfl
  have hg (q : ComplexPoint (MvPolynomial ι R)) (hq : restrict R q ∈ a.target) :
      ContinuousAt g q :=
    ((a.symm.continuousAt hq).comp continuous_restrict.continuousAt).prodMk
      (continuous_pi fun i => continuous_eval (X i)).continuousAt
  let e : OpenPartialHomeomorph (E × (ι → ℂ)) (ComplexPoint (MvPolynomial ι R)) :=
    { toFun := b
      invFun := g
      source := {z | z.1 ∈ a.source}
      target := {q | restrict R q ∈ a.target}
      map_source' := fun z hz => by
        change restrict R (polynomialPoint (a z.1) z.2) ∈ a.target
        rw [restrict_polynomialPoint]
        exact a.map_source hz
      map_target' := fun q hq => a.map_target hq
      left_inv' := fun z hz => by
        simp only [g, b, restrict_polynomialPoint, a.left_inv (show z.1 ∈ a.source from hz),
          polynomialPoint_X]
      right_inv' := fun q hq => by
        simp only [b, g, a.right_inv (show restrict R q ∈ a.target from hq),
          polynomialPoint_restrict]
      continuousOn_toFun := fun z hz => (hb z hz).continuousAt.continuousWithinAt
      continuousOn_invFun := fun q hq => (hg q hq).continuousWithinAt
      open_source := a.open_source.preimage continuous_fst
      open_target := a.open_target.preimage continuous_restrict }
  exact ⟨e, rfl, rfl, fun _ => rfl, fun _ => rfl, hb⟩

end UniformSkoda.Reduction.ComplexPoint
