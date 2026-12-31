module

public import UniformSkoda.Toroidal.ChartRing

/-!
# Clearing negative exponents off a single ray

Over the open stratum of an old component, all other coordinates are
units. A character is regular there exactly when its order at this
component is nonnegative.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open AddMonoidAlgebra

variable {r M : ℕ}

namespace Weight

variable (w : Weight r)

@[expose] def others (M : ℕ) (i : Idx r) : w.normalized M :=
  ∑ j ∈ Finset.univ.erase i, w.m j • w.extend M ⟨w.old M j,w.raw_old M j⟩

theorem others_term (i : Idx r) :
    algebraMap (w.RootRing M) (w.NormalRing M) (w.rest M i) = single (w.others M i) 1 := by
  simp only [rest,original,map_prod,include_term,single_pow,one_pow]
  rw [prod_single,Finset.prod_const_one]
  rfl

theorem others_value (i k : Idx r) :
    (w.others M i).val (w.dilate M (axis k)) = if k = i then 0 else (w.m k : ℤ) * M := by
  rw [others,AddSubmonoid.coe_finsetSum,LinearMap.sum_apply]
  have he (j : Idx r) :
      (w.m j • w.extend M ⟨w.old M j,w.raw_old M j⟩).val (w.dilate M (axis k)) =
        (w.m j : ℤ) * ((M : ℤ) * axis k j) := by
    change (w.m j • w.old M j) _ = _
    rw [← natCast_zsmul,LinearMap.smul_apply,smul_eq_mul,old_apply,
      expand_dilate,Pi.smul_apply,smul_eq_mul]
  simp only [he]
  by_cases hk : k = i
  · rw [ite_eq_left hk]
    exact Finset.sum_eq_zero fun j hj => by
      have h := (Finset.mem_erase.mp hj).1
      simp [axis_apply,hk,h]
  rw [ite_eq_right hk,Finset.sum_eq_single k]
  · simp
  · intro j _ h
    simp [axis_apply,h]
  simp [hk]

theorem clear_others (hM : 0 < M) (i : Idx r) (a : Word r)
    (ha : 0 ≤ a (w.dilate M (axis i))) :
    ∃ N : ℕ, N • (w.others M i).val + a ∈ w.normalized M := by
  obtain ⟨N,hN⟩ := (finite_range (fun k => (-a (w.dilate M (axis k))).toNat)).bddAbove
  refine ⟨N,fun k => ?_⟩
  rw [← natCast_zsmul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,others_value]
  by_cases hk : k = i
  · simpa [hk] using ha
  rw [ite_eq_right hk]
  have h : 1 ≤ (w.m k : ℤ) * M := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (w.pos k) hM).ne')
  have h' := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg N)
  have hm : (-a (w.dilate M (axis k))).toNat ≤ N := hN (mem_range_self k)
  omega

end Weight

end UniformSkoda.Toroidal
