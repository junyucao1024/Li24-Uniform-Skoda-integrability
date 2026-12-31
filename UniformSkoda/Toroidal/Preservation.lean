module

public import UniformSkoda.Toroidal.Evaluation

/-!
# The generic stratum survives reduction

Over a point of just one old divisor exactly one chart variable can
vanish. Its ray is forced by the old multiplicity. The normalization
already carries the ratio between the exceptional coordinate and the
appropriate power of the new parameter.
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

@[expose] def Reduced : Prop := ∀ t : D.tops, ∀ v ∈ t.val, w.ht v = (M : ℤ)

/-- A single component has multiplicity one in the new parameter. -/
theorem parameter_reduced (h : D.Reduced) (y : D.Affine s) :
    D.parameter s y = ∏ i, y i := by simp [parameter_apply,D.order_one s h]

theorem project_ne_iff (y : D.Affine s) (i : Idx r) :
    D.project s y i ≠ 0 ↔ ∀ v : s.val, y v = 0 → v.val i = 0 := by
  rw [project_apply,Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,forall_true_left]
  refine forall_congr' fun v => ?_
  have h : 0 ≤ v.val i := (D.level s _ v.property).1 i
  by_cases hv : v.val i = 0
  · simp [hv]
  rw [pow_ne_zero_iff (by omega : (v.val i).toNat ≠ 0)]
  simp [hv]

theorem single_ray (h : D.Reduced) (i : Idx r) {y : D.Affine s}
    (ho : ∀ j, j ≠ i → D.project s y j ≠ 0) {v : s.val} (hv : y v = 0) :
    v.val = ((M / w.m i : ℕ) : ℤ) • axis i := by
  have h' : v.val = v.val i • axis i := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    simp [axis_apply,hj,(D.project_ne_iff s y j).mp (ho j hj) v hv]
  have he := h s _ v.property
  rw [h',map_smul,Weight.ht_axis,smul_eq_mul] at he
  have hc := Nat.div_mul_cancel (D.dvd h i)
  have he' : v.val i = ((M / w.m i : ℕ) : ℤ) := by
    apply mul_right_cancel₀ (show (w.m i : ℤ) ≠ 0 by exact_mod_cast (w.pos i).ne')
    rw [he]
    exact_mod_cast hc.symm
  exact h'.trans (by rw [he'])

theorem single_zero (h : D.Reduced) (i : Idx r) {y : D.Affine s}
    (ho : ∀ j, j ≠ i → D.project s y j ≠ 0) (hz : D.parameter s y = 0) :
    ∃! v, y v = 0 := by
  obtain ⟨v,hv⟩ := not_forall.mp (mt (D.parameter_ne_iff s y).mpr (not_not.mpr hz))
  refine ⟨v,not_not.mp hv,fun u hu => Subtype.ext ?_⟩
  rw [D.single_ray s h i ho hu,D.single_ray s h i ho (not_not.mp hv)]

/-- τ^(M/mᵢ)/fᵢ is regular in the saturation, including on fᵢ=0. -/
@[expose] def branch (w : Weight r) (M : ℕ) (i : Idx r) : Word r :=
  ((M / w.m i : ℕ) : ℤ) • coord 0 - w.old M i

theorem branch_equation (h : D.Reduced) (i : Idx r) :
    (w.m i : ℤ) • branch w M i =
      ∑ j ∈ Finset.univ.erase i, (w.m j : ℤ) • w.old M j := by
  rw [branch,smul_sub,smul_smul,← Nat.cast_mul,Nat.mul_div_cancel' (D.dvd h i),
    ← w.ramification M,Finset.sum_erase_eq_sub (Finset.mem_univ i)]

theorem branch_mem (h : D.Reduced) (i : Idx r) : branch w M i ∈ w.normalized M := by
  apply (w.saturation D.pos _).mpr
  refine ⟨w.m i,w.pos i,?_⟩
  rw [← natCast_zsmul,D.branch_equation h i]
  exact (w.raw M).sum_mem fun j _ => by
    rw [natCast_zsmul]
    exact (w.raw M).nsmul_mem (w.raw_old M _) _


/-- The integral fraction and the character defined by saturation are
the same element of the normalization. Cancel in the domain before
evaluating at a boundary point. -/
theorem branch_character [NeZero M] (h : D.Reduced) (i : Idx r) :
    w.normalization (w.branchSection (D.dvd h i)) =
      single ⟨branch w M i, D.branch_mem h i⟩ 1 := by
  have hn : algebraMap (w.RootRing M) (w.NormalRing M) (w.original M i) ≠ 0 :=
    fun he => w.original_ne i (w.injective (he.trans (map_zero _).symm))
  apply mul_right_cancel₀ hn
  have he := congrArg w.normalization (w.branchSection_mul (D.dvd h i))
  rw [map_mul,AlgEquiv.commutes,AlgEquiv.commutes] at he
  rw [he,map_pow,Weight.original,Weight.tau,include_term,include_term,
    single_mul_single,one_mul,single_pow,one_pow]
  congr 1
  apply Subtype.ext
  change (M / w.m i) • coord 0 = branch w M i + w.old M i
  rw [branch,sub_add_cancel,natCast_zsmul]

theorem branch_value [NeZero M] (h : D.Reduced) (i : Idx r) (y : D.Affine s) :
    D.normalPoint s y (w.branchSection (D.dvd h i)) = D.mono s (branch w M i) y := by
  rw [normalPoint_eq,D.branch_character h i,point_value]

theorem branch_factor (h : D.Reduced) (i : Idx r) (y : D.Affine s) :
    D.mono s (branch w M i) y * D.project s y i = D.parameter s y ^ (M / w.m i) := by
  have : NeZero M := ⟨D.pos.ne'⟩
  rw [← D.branch_value s h,← D.normalPoint_original s,← map_mul,
    w.branchSection_mul,map_pow,map_pow,D.normalPoint_tau]

theorem branch_power (h : D.Reduced) (i : Idx r) (y : D.Affine s) :
    D.mono s (branch w M i) y ^ w.m i =
      ∏ j ∈ Finset.univ.erase i, D.project s y j ^ w.m j := by
  have : NeZero M := ⟨D.pos.ne'⟩
  rw [← D.branch_value s h,← map_pow,w.branchSection_pow,Weight.rest,map_prod,map_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [map_pow,map_pow,D.normalPoint_original]

theorem branch_ne (h : D.Reduced) (i : Idx r) {y : D.Affine s}
    (ho : ∀ j, j ≠ i → D.project s y j ≠ 0) : D.mono s (branch w M i) y ≠ 0 := by
  rw [← pow_ne_zero_iff (w.pos i).ne',D.branch_power s h i]
  exact Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (ho j (Finset.mem_erase.mp hj).1)

end Cells

end UniformSkoda.Toroidal
