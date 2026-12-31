module

public import UniformSkoda.Toroidal.Quotient

/-!
# Evaluation on the normalized base change

The semistable chart maps to a point of the integral closure, including
on the boundary. Its image in the cyclic cover has the original
coordinates and the prescribed base parameter.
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

@[expose] def monomialMap (y : D.Affine s) :
    Multiplicative (w.normalized M) →* ℂ where
  toFun a := D.mono s a.toAdd.val y
  map_one' := by simp [mono]
  map_mul' a b := by
    change D.mono s (a.toAdd.val + b.toAdd.val) y = _ * _
    rw [mono,mono,mono,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [LinearMap.add_apply,Int.toNat_add (D.normalized_regular s a.toAdd.property i)
        (D.normalized_regular s b.toAdd.property i),pow_add]

@[expose] def point (y : D.Affine s) : w.NormalRing M →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ _ (D.monomialMap s y)

theorem point_value (y : D.Affine s) (a : w.normalized M) :
    D.point s y (single a 1) = D.mono s a.val y := by
  rw [point,lift_single,one_smul]
  rfl

variable [NeZero M]

def normalPoint (y : D.Affine s) : w.Closure M →+* ℂ :=
  (D.point s y).toRingHom.comp w.normalization.toRingEquiv.toRingHom

theorem normalPoint_eq (y : D.Affine s) (a : w.Closure M) :
    D.normalPoint s y a = D.point s y (w.normalization a) := by rfl

theorem normalPoint_original (y : D.Affine s) (i : Idx r) :
    D.normalPoint s y (algebraMap (w.RootRing M) (w.Closure M) (w.original M i)) =
      D.project s y i := by
  rw [normalPoint_eq,AlgEquiv.commutes,Weight.original,Weight.include_term,point_value]
  rfl

theorem normalPoint_tau (y : D.Affine s) :
    D.normalPoint s y (algebraMap (w.RootRing M) (w.Closure M) (w.tau M)) =
      D.parameter s y := by
  rw [normalPoint_eq,AlgEquiv.commutes,Weight.tau,Weight.include_term,point_value]
  rfl

end Cells

end UniformSkoda.Toroidal
