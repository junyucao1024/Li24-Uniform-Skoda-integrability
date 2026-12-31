module

public import UniformSkoda.Toroidal.Closure
public import Mathlib.RingTheory.IsAdjoinRoot

/-!
# Uniqueness of reduced exponents on the cyclic base change

The extra coordinate of weight one detects the residue of the power
of τ modulo M. Once the residue is fixed every old exponent is unique.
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

abbrev CoordinateRing (r : ℕ) := MvPolynomial (Idx r) ℂ

/-- Multi-indices for the original coordinates. -/
@[expose] def oldPowers (M : ℕ) : (Idx r →₀ ℕ) →+ w.raw M where
  toFun m := ∑ i, m i • (⟨w.old M i,w.raw_old M i⟩ : w.raw M)
  map_zero' := by simp
  map_add' x y := by simp only [add_apply,add_smul,Finset.sum_add_distrib]

theorem powers_single (i : Idx r) :
    w.oldPowers M (Finsupp.single i 1) = ⟨w.old M i,w.raw_old M i⟩ := by
  change (∑ k, (Finsupp.single i 1 : Idx r →₀ ℕ) k •
    (⟨w.old M k,w.raw_old M k⟩ : w.raw M)) = _
  rw [Finset.sum_eq_single i]
  · rw [Finsupp.single_eq_same,one_smul]
  · intro k _ hk
    rw [Finsupp.single_eq_of_ne hk,zero_smul]
  · simp

theorem powers_degree (m : Idx r →₀ ℕ) (i : Idx r) :
    (w.oldPowers M m).val (w.dilate M (axis i)) = (M : ℤ) * m i := by
  change (∑ j, m j • (⟨w.old M j,w.raw_old M j⟩ : w.raw M)).val _ = _
  rw [AddSubmonoid.coe_finsetSum,LinearMap.sum_apply,Finset.sum_eq_single i]
  · change (m i • w.old M i) _ = _
    rw [← natCast_zsmul,LinearMap.smul_apply,smul_eq_mul,old_apply,expand_dilate,
      Pi.smul_apply,axis_self,smul_eq_mul,mul_one,mul_comm]
  · intro k _ hk
    change (m k • w.old M k) _ = _
    rw [← natCast_zsmul,LinearMap.smul_apply,old_apply,expand_dilate,Pi.smul_apply,
      axis_apply,ite_eq_right hk,smul_zero,smul_zero]
  · simp

@[expose] def exponent (M j : ℕ) (m : Idx r →₀ ℕ) : w.raw M :=
  w.oldPowers M m + j • (⟨coord 0,w.raw_base M⟩ : w.raw M)

theorem exp_degree (j : ℕ) (m : Idx r →₀ ℕ) (i : Idx r) :
    (w.exponent M j m).val (w.dilate M (axis i)) =
      (M : ℤ) * m i + (j : ℤ) * w.m i := by
  change ((w.oldPowers M m).val + j • (coord 0 : Word r)) (w.dilate M (axis i)) = _
  rw [LinearMap.add_apply,powers_degree,← natCast_zsmul,LinearMap.smul_apply,smul_eq_mul,
    coord_apply,dilate_zero,ht_axis]

theorem exp_unique {j k : ℕ} (hj : j < M) (hk : k < M) {a b : Idx r →₀ ℕ}
    (he : w.exponent M j a = w.exponent M k b) : j = k ∧ a = b := by
  have h (i : Idx r) := (w.exp_degree (M := M) j a i).symm.trans
    ((congrArg (fun x : w.raw M => x.val (w.dilate M (axis i))) he).trans
    (w.exp_degree k b i))
  have hjk : j = k := by
    have hp := h 0
    rw [w.unit,Nat.cast_one,mul_one,mul_one] at hp
    have hg := congrArg (fun z : ℤ => z % (M : ℤ)) hp
    simp only [Int.mul_add_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (show (j : ℤ) < M by omega),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (show (k : ℤ) < M by omega)] at hg
    omega
  subst k
  refine ⟨rfl,?_⟩
  ext i
  exact Nat.cast_injective (R := ℤ)
    (mul_left_cancel₀ (show (M : ℤ) ≠ 0 by omega) (add_right_cancel (h i)))

/-- The coefficient ring of the original variables in the cyclic cover. -/
scoped instance : Algebra (CoordinateRing r) (w.RootRing M) :=
  (mapDomainRingHom ℂ (w.oldPowers M)).toAlgebra

theorem send_index (i : Idx r) :
    algebraMap (CoordinateRing r) (w.RootRing M) (MvPolynomial.X i) = w.original M i := by
  change mapDomain (w.oldPowers M) (single (Finsupp.single i 1) 1) = _
  rw [mapDomain_single,powers_single]
  rfl

theorem send_constant (c : ℂ) :
    algebraMap (CoordinateRing r) (w.RootRing M) (MvPolynomial.C c) = single 0 c := by
  change mapDomain (w.oldPowers M) (single 0 c) = _
  rw [mapDomain_single,map_zero]

theorem one_term (m : Idx r →₀ ℕ) (c : ℂ) (j : ℕ) :
    algebraMap (CoordinateRing r) (w.RootRing M) (single m c) * w.tau M ^ j =
      single (w.exponent M j m) c := by
  change mapDomain (w.oldPowers M) (single m c) * _ = _
  rw [mapDomain_single,tau,single_pow,one_pow,single_mul_single,mul_one]
  rfl

theorem coeff_term (p : CoordinateRing r) {j k : ℕ} (hj : j < M) (hk : k < M)
    (m : Idx r →₀ ℕ) :
    (algebraMap (CoordinateRing r) (w.RootRing M) p * w.tau M ^ j).coeff (w.exponent M k m) =
      if j = k then p.coeff m else 0 := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [map_add,add_mul,coeff_add,add_apply,hp,hq,coeff_add,add_apply]
    split <;> simp
  | single n c =>
    rw [one_term,coeff_single,coeff_single,Finsupp.single_apply,Finsupp.single_apply]
    by_cases h : w.exponent M j n = w.exponent M k m
    · obtain ⟨rfl,rfl⟩ := w.exp_unique hj hk h
      simp
    rw [ite_eq_right (Ne.symm h)]
    by_cases hjk : j = k
    · rw [ite_eq_left hjk,ite_eq_right]
      rintro rfl
      exact h (by rw [hjk])
    simp [hjk]

end Weight

end UniformSkoda.Toroidal
