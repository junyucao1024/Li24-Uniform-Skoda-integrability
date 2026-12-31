module

public import UniformSkoda.Reduction.Polynomial
public import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# A complex parameter chart on a smooth affine algebraic curve

Locally a smooth curve admits a standard smooth presentation of relative
dimension one. Its étale map to the affine line gives a genuine analytic
chart on the complex points. The centred coordinate is a regular function
on that affine neighbourhood.
-/

public section

open Set MvPolynomial
open scoped Topology

namespace UniformSkoda.Reduction.ComplexPoint

variable {R : Type*} [CommRing R] [Algebra ℂ R]

private theorem linePoint_analytic (c z : ℂ) :
    HolomorphicAt (fun w : ℂ => polynomialPoint (AlgHom.id ℂ ℂ)
      (fun _ : Fin 1 => w + c)) z := by
  have h : HolomorphicAt (fun _ : ℂ => AlgHom.id ℂ ℂ) z := fun _ => analyticAt_const
  exact h.polynomialPoint fun i => analyticAt_id.fun_add analyticAt_const

private noncomputable def lineChart (c : ℂ) :
    OpenPartialHomeomorph ℂ (ComplexPoint (MvPolynomial (Fin 1) ℂ)) where
  toFun w := polynomialPoint (AlgHom.id ℂ ℂ) (fun _ => w + c)
  invFun p := p (X 0) - c
  source := univ
  target := univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' w _ := by simp
  right_inv' p _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [Subsingleton.elim i 0, polynomialPoint_X, sub_add_cancel]
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun w _ := (linePoint_analytic c w).continuousAt.continuousWithinAt
  continuousOn_invFun := ((continuous_eval (X 0)).sub continuous_const).continuousOn

/-- On an affine standard smooth chart of relative dimension one, the
chart on complex points is inverse to a regular local parameter. -/
theorem exists_curve_chart [Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ R]
    (p : ComplexPoint R) :
    ∃ (s : R) (a : OpenPartialHomeomorph ℂ (ComplexPoint R)),
      0 ∈ a.source ∧ a 0 = p ∧ p s = 0 ∧
      (∀ z ∈ a.source, HolomorphicAt (a : ℂ → ComplexPoint R) z) ∧
      (∀ z ∈ a.source, a z s = z) ∧ ∀ q, a.symm q = q s := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 ℂ R
  let := g.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin 1) ℂ) R :=
    IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  have : Algebra.Etale (MvPolynomial (Fin 1) ℂ) R := hg.toAlgebra
  let q := restrict (MvPolynomial (Fin 1) ℂ) p
  let c := q (X 0)
  let s := algebraMap (MvPolynomial (Fin 1) ℂ) R (X 0) - algebraMap ℂ R c
  have hs (r : ComplexPoint R) : r s = restrict (MvPolynomial (Fin 1) ℂ) r (X 0) - c := by
    unfold s
    rw [map_sub, r.commutes]
    rfl
  have he : lineChart c 0 = q := by
    apply MvPolynomial.algHom_ext
    intro i
    change polynomialPoint (AlgHom.id ℂ ℂ) (fun _ => 0 + c) (X i) = _
    rw [polynomialPoint_X, zero_add, Subsingleton.elim i 0]
  obtain ⟨a, ha, hp, _, hh, _, _, hsym⟩ :=
    exists_etale_chart p (lineChart c) (x := 0) trivial he (fun z _ => linePoint_analytic c z)
  have hsym' (r : ComplexPoint R) : a.symm r = r s := (hsym r).trans (hs r).symm
  exact ⟨s, a, ha, hp, (hs p).trans (sub_self c), hh,
    fun z hz => (hsym' (a z)).symm.trans (a.left_inv hz), hsym'⟩

/-- A standard smooth neighbourhood of the point suffices. Its chart
parametrizes an open subset of the original affine curve, and all regular
functions of that curve are holomorphic there. -/
theorem exists_curve_chart_of_local (p : ComplexPoint R) (f : R) (hf : p f ≠ 0)
    [Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ (Localization.Away f)] :
    ∃ a : OpenPartialHomeomorph ℂ (ComplexPoint R), 0 ∈ a.source ∧ a 0 = p ∧
      (∀ z ∈ a.source, HolomorphicAt (a : ℂ → ComplexPoint R) z) ∧
      ∃ (r : R) (n : ℕ), ∀ z ∈ a.source, a z f ≠ 0 ∧ a z r = z * a z f ^ n := by
  obtain ⟨q, hq⟩ := exists_point_away f p hf
  obtain ⟨s, b, hb, hbq, _, hh, hbs, _⟩ := exists_curve_chart q
  obtain ⟨e, _, het, he⟩ := exists_away_chart f p hf
  let a := b.trans e.symm
  have ha (z : ℂ) : a z = restrict R (b z) := congrFun he _
  have ha0 : 0 ∈ a.source := ⟨hb, show b 0 ∈ e.target by rw [het]; exact trivial⟩
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj f s
  refine ⟨a, ha0, by rw [ha, hbq, hq], ?_, r, n, ?_⟩
  · intro z hz r
    simp only [ha, restrict_apply]
    exact hh z hz.1 _
  · intro z hz
    have h := restrict_away_ne_zero f (b z)
    rw [ha]
    refine ⟨h, ?_⟩
    have hs := (away_eval f (b z) s r n hr).symm.trans (hbs z hz.1)
    exact (div_eq_iff (pow_ne_zero n h)).mp hs

end UniformSkoda.Reduction.ComplexPoint
