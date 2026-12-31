module

public import UniformSkoda.Toroidal.LyingOver

/-!
# The normalized point and the surviving stratum

First take a point of the finite normalization. Every such choice
has exactly one lift to a chosen chart containing the old ray. This
statement applies at zero as well as off the central fibre.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open AddMonoidAlgebra Weight

variable {r M : ℕ}

namespace Weight

variable (w : Weight r)

variable [NeZero M]

/-- Lift prescribed values of the base and all old coordinates.
The equation of the cyclic cover is the only compatibility condition. -/
theorem point_above (f : Tuple r) (τ : ℂ) (he : w.prod f = τ ^ M) :
    ∃ P : w.Closure M →+* ℂ,
      P (algebraMap (w.RootRing M) (w.Closure M) (w.tau M)) = τ ∧
      (∀ j, P (algebraMap (w.RootRing M) (w.Closure M) (w.original M j)) = f j) ∧
      ∀ z : ℂ, P (algebraMap (w.RootRing M) (w.Closure M) (single 0 z)) = z := by
  have h : (w.equation M).eval₂ (MvPolynomial.eval f) τ = 0 := by
    rw [equation,Polynomial.eval₂_sub,Polynomial.eval₂_X_pow,Polynomial.eval₂_C]
    simp only [map_prod,map_pow,MvPolynomial.eval_X,← he,prod,sub_self]
  let g := (w.cyclic (M := M)).lift (MvPolynomial.eval f) τ h
  have hg (p : CoordinateRing r) :
      g (algebraMap (CoordinateRing r) (w.RootRing M) p) = MvPolynomial.eval f p :=
    w.cyclic.lift_algebraMap h p
  have hz (z : ℂ) : g (single 0 z) = z := by
    rw [← w.send_constant,hg,MvPolynomial.eval_C]
  have hi : Function.Injective (algebraMap (w.RootRing M) (w.Closure M)) := by
    intro a b hab
    apply IsFractionRing.injective (w.RootRing M) (FractionRing (w.RootRing M))
    exact congrArg Subtype.val hab
  have : Module.Finite (w.RootRing M) (w.Closure M) := w.finite_closure
  obtain ⟨P,hP⟩ := extend_finite hi g (fun z => ⟨_,hz z⟩)
  refine ⟨P,?_,fun j => ?_,fun z => (hP _).trans (hz z)⟩
  · have ht : (w.cyclic (M := M)).root = w.tau M := w.cyclic_root
    rw [hP,← ht]
    exact w.cyclic.lift_root h
  · rw [hP,← w.send_index,hg,MvPolynomial.eval_X]

end Weight

namespace Cells

variable {w : Weight r} (D : Cells w M) (s : D.tops) [NeZero M]

theorem chartMap_constant (z : ℂ) :
    D.chartMap s (algebraMap (w.RootRing M) (w.Closure M) (single 0 z)) =
      MvPolynomial.C z := by
  rw [chartMap_apply,AlgEquiv.commutes,include_term,polynomial_term,map_zero,map_zero]
  rfl

theorem unique_lift {i : Idx r} (hi : D.AxisIn s i) (P : w.Closure M →+* ℂ)
    (hz : ∀ z : ℂ, P (algebraMap (w.RootRing M) (w.Closure M) (single 0 z)) = z)
    (ho : ∀ j, j ≠ i → P (algebraMap (w.RootRing M) (w.Closure M) (w.original M j)) ≠ 0) :
    ∃! y : D.Affine s, ∀ a, D.normalPoint s y a = P a := by
  have hn : P (algebraMap (w.RootRing M) (w.Closure M) (w.rest M i)) ≠ 0 := by
    rw [rest,map_prod,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [map_pow,map_pow]
    exact pow_ne_zero _ (ho j (Finset.mem_erase.mp hj).1)
  obtain ⟨g,hg,hu⟩ := lift_on_open _ _ (D.isomorphism_over_stratum s hi) P hn
  let y : D.Affine s := fun j => g (MvPolynomial.X j)
  have hy : MvPolynomial.eval y = g := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [MvPolynomial.eval_C,← D.chartMap_constant s z,hg,hz]
    exact fun j => MvPolynomial.eval_X j
  refine ⟨y,fun a => ?_,fun z h => ?_⟩
  · rw [← eval_chartMap,hy,hg]
  · have h' := hu (MvPolynomial.eval z) fun a => (D.eval_chartMap s _ a).trans (h a)
    funext j
    exact (MvPolynomial.eval_X (f := z) j).symm.trans (DFunLike.congr_fun h' _)

theorem over_axis {i : Idx r} (h : D.Reduced) (hi : D.AxisIn s i)
    (f : Tuple r) (hf : ∀ j, f j = 0 ↔ j = i) :
    ∃ y : D.Affine s, D.project s y = f ∧ D.parameter s y = 0 ∧ ∃! v, y v = 0 := by
  have he : w.prod f = (0 : ℂ) ^ M := by
    rw [zero_pow D.pos.ne']
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [(hf i).mpr rfl,zero_pow (w.pos i).ne'])
  obtain ⟨P,hP,hf',hz⟩ := w.point_above f 0 he
  have hn : ∀ j, j ≠ i → f j ≠ 0 := fun j hj => mt (hf j).mp hj
  obtain ⟨y,hy,_⟩ := D.unique_lift s hi P hz
    (fun j hj => (hf' j).trans_ne (hn j hj))
  have hproj : D.project s y = f := by
    funext j
    rw [← D.normalPoint_original s,hy,hf']
  have ht : D.parameter s y = 0 := by rw [← D.normalPoint_tau s,hy,hP]
  exact ⟨y,hproj,ht,D.single_zero s h i (hproj.symm ▸ hn) ht⟩

end Cells

end UniformSkoda.Toroidal
