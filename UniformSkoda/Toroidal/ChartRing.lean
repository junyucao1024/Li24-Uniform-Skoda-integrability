module

public import UniformSkoda.Toroidal.Preservation
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Coordinate rings of the unimodular charts
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open AddMonoidAlgebra Weight

variable {r M : ℕ} {w : Weight r}

namespace Cells

variable (D : Cells w M) (s : D.tops)

/-- Nonnegative exponents of a normalized monomial in the smooth chart. -/
@[expose] def polyIndex : w.normalized M →+ (s.val →₀ ℕ) where
  toFun a := Finsupp.equivFunOnFinite.symm fun i => (a.val (D.lifted s i)).toNat
  map_zero' := by ext; simp
  map_add' a b := by
    ext i
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply,AddSubmonoid.coe_add,
      LinearMap.add_apply,add_apply]
    exact Int.toNat_add (D.normalized_regular s a.property i) (D.normalized_regular s b.property i)

theorem polyIndex_apply (a : w.normalized M) (i : s.val) :
    (D.polyIndex s a i : ℤ) = a.val (D.lifted s i) :=
  Int.toNat_of_nonneg (D.normalized_regular s a.property i)

theorem polyIndex_injective : Function.Injective (D.polyIndex s) := by
  intro a b h
  apply Subtype.ext
  rw [← D.decompose_word s a.val,← D.decompose_word s b.val]
  simp only [← D.polyIndex_apply,h]

@[expose] def polynomial : w.NormalRing M →ₐ[ℂ] MvPolynomial s.val ℂ :=
  mapDomainAlgHom ℂ ℂ (D.polyIndex s)

theorem polynomial_injective : Function.Injective (D.polynomial s) :=
  mapDomain_injective (D.polyIndex_injective s)

theorem polynomial_term (a : w.normalized M) (z : ℂ) :
    D.polynomial s (single a z) = single (D.polyIndex s a) z :=
  mapDomain_single

theorem eval_polynomial (y : D.Affine s) (x : w.NormalRing M) :
    MvPolynomial.eval y (D.polynomial s x) = D.point s y x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,h,k,map_add]
  | single a z =>
    rw [polynomial_term,point,lift_single]
    change MvPolynomial.eval y (MvPolynomial.monomial (D.polyIndex s a) z) =
      z * D.mono s a.val y
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
    rfl

variable [NeZero M]

/-- Morphism from the chart to the normalization, on coordinate rings. -/
@[expose] def chartMap : w.Closure M →+* MvPolynomial s.val ℂ :=
  (D.polynomial s).toRingHom.comp w.normalization.toRingEquiv.toRingHom

theorem chartMap_injective : Function.Injective (D.chartMap s) :=
  (D.polynomial_injective s).comp w.normalization.injective

theorem chartMap_apply (x : w.Closure M) :
    D.chartMap s x = D.polynomial s (w.normalization x) := rfl

theorem eval_chartMap (y : D.Affine s) (x : w.Closure M) :
    MvPolynomial.eval y (D.chartMap s x) = D.normalPoint s y x :=
  (D.eval_polynomial s y _).trans (D.normalPoint_eq s y x).symm

end Cells

end UniformSkoda.Toroidal
