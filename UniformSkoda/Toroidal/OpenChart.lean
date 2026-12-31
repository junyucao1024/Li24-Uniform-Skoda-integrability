module

public import UniformSkoda.Toroidal.OpenCone

/-!
# The open stratum in a subdivision

Every polynomial on a chart meeting the open stratum is the pullback
of a function on the normalization after clearing a power of the product
of the other old coordinates.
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

/-- One ray of the chart lies on the indicated axis. -/
@[expose] def AxisIn (i : Idx r) : Prop :=
  ∃ v : s.val, 0 < v.val i ∧ ∀ j, j ≠ i → v.val j = 0

theorem regular_along_axis {i : Idx r} (hi : D.AxisIn s i)
    (a : Word r) (h : ∀ v : s.val, 0 ≤ a (D.lifted s v)) :
    0 ≤ a (w.dilate M (axis i)) := by
  obtain ⟨v,hv,he⟩ := hi
  have h' : v.val = v.val i • axis i := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    simp [axis_apply,hj,he j hj]
  apply nonneg_of_mul_nonneg_right _ hv
  rw [← smul_eq_mul,← map_smul,← map_smul,← h',← D.expand_lifted s v,
    Weight.dilate_expand,map_smul,smul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (h _)

/-- The character of a monomial in the smooth coordinates. -/
@[expose] def wordOf (m : s.val →₀ ℕ) : Word r := ∑ v : s.val, (m v : ℤ) • D.dual s v

theorem wordOf_eval (m : s.val →₀ ℕ) (v : s.val) :
    D.wordOf s m (D.lifted s v) = (m v : ℤ) := by
  simp [wordOf,LinearMap.sum_apply,dual_eval]

theorem clear_term {i : Idx r} (hi : D.AxisIn s i) (m : s.val →₀ ℕ) :
    ∃ b : w.normalized M, ∃ N : ℕ,
      D.polyIndex s b = N • D.polyIndex s (w.others M i) + m := by
  obtain ⟨N,hN⟩ := w.clear_others D.pos i (D.wordOf s m)
    (D.regular_along_axis s hi _ (fun v => by rw [wordOf_eval]; positivity))
  refine ⟨⟨_,hN⟩,N,?_⟩
  ext v
  apply Nat.cast_injective (R := ℤ)
  rw [polyIndex_apply]
  conv_rhs => rw [add_apply]
  change (N • (w.others M i).val + D.wordOf s m) (D.lifted s v) =
    ((N • D.polyIndex s (w.others M i)) v + m v : ℕ)
  rw [← natCast_zsmul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    wordOf_eval,Nat.cast_add,← polyIndex_apply]
  simp

theorem clear_polynomial {i : Idx r} (hi : D.AxisIn s i) (p : MvPolynomial s.val ℂ) :
    ∃ b : w.NormalRing M, ∃ N : ℕ, D.polynomial s b =
      D.polynomial s (single (w.others M i) 1) ^ N * p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,0,by simp⟩
  | add p q h k =>
    obtain ⟨b,m,hb⟩ := h
    obtain ⟨c,n,hc⟩ := k
    let a : w.NormalRing M := single (w.others M i) 1
    refine ⟨a^n*b+a^m*c,m+n,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,hb,hc,pow_add]
    unfold a
    ring
  | single m z =>
    obtain ⟨b,N,he⟩ := D.clear_term s hi m
    refine ⟨single b z,N,?_⟩
    rw [polynomial_term,polynomial_term,single_pow,one_pow,single_mul_single,he,one_mul]

variable [NeZero M]

/-- No change over the smooth normalized locus above an old open
stratum. This is a ring isomorphism on the entire principal open,
including the vanishing divisor. -/
theorem isomorphism_over_stratum {i : Idx r} (hi : D.AxisIn s i) :
    Function.Bijective (Localization.awayMap (D.chartMap s)
      (algebraMap (w.RootRing M) (w.Closure M) (w.rest M i))) := by
  constructor
  · apply Localization.awayMap_injective_iff.mpr
    intro a ha
    have he : a = 0 := D.chartMap_injective s (ha.trans (map_zero _).symm)
    exact ⟨0,by simp [he]⟩
  apply Localization.awayMap_surjective_iff.mpr
  intro p
  obtain ⟨b,N,hb⟩ := D.clear_polynomial s hi p
  refine ⟨w.normalization.symm b,N,?_⟩
  rw [chartMap_apply,AlgEquiv.apply_symm_apply,chartMap_apply,AlgEquiv.commutes,
    Weight.others_term,hb]

theorem eval_other_ne {i : Idx r} {y : D.Affine s}
    (ho : ∀ j, j ≠ i → D.project s y j ≠ 0) :
    D.normalPoint s y (algebraMap (w.RootRing M) (w.Closure M) (w.rest M i)) ≠ 0 := by
  rw [rest,map_prod,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [map_pow,map_pow,normalPoint_original]
  exact pow_ne_zero _ (ho j (Finset.mem_erase.mp hj).1)

end Cells

end UniformSkoda.Toroidal
