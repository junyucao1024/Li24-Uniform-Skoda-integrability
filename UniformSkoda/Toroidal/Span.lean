module

public import UniformSkoda.Toroidal.Cells

/-!
# Saturation at the new height gives a basis on each maximal cell

To move from a closed to a full dimensional cone, perturb its interior
sum by a single coordinate vector. Strict concavity bounds the required
integer dilation independently of the competing cell.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Desingularization.SemistableReduction KnudsenMumfordWaterman

variable {r M : ℕ} {w : Weight r}

namespace Cells

variable (D : Cells w M) (s : D.tops)

theorem move_inside (x : Vec r) (hx : 0 ≤ x) :
    ∃ N : ℤ, Cone s.val (N • D.inside s + x) := by
  let a := fun t : D.tops => |D.slope s x - D.slope t x|
  let N := (∑ t, a t) + 1
  have hN : 0 < N := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
  obtain ⟨t,ht⟩ := D.cover (N • D.inside s + x)
    (add_nonneg (smul_nonneg hN.le (D.inside_nonneg s)) hx)
  refine ⟨N,?_⟩
  suffices s = t by subst t; exact ht
  by_contra h
  have h₁ : D.slope s x - D.slope t x < N :=
    (le_abs_self _).trans_lt (lt_add_of_le_of_pos
      (Finset.single_le_sum (f := a) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)) one_pos)
  have h₂ := D.ge_cone s t ht
  rw [map_add,map_smul,map_add (D.slope s),map_smul,smul_eq_mul,smul_eq_mul] at h₂
  have h₃ : D.slope s (D.inside s) + 1 ≤ D.slope t (D.inside s) := D.inside_strict s t h
  linarith [mul_le_mul_of_nonneg_left h₃ hN.le]

theorem span_nonneg (x : Vec r) (hx : 0 ≤ x) (hd : (M : ℤ) ∣ w.ht x) :
    x ∈ Submodule.span ℤ (s.val : Set (Vec r)) := by
  obtain ⟨N,hN⟩ := D.move_inside s x hx
  have hi : D.inside s ∈ Submodule.span ℤ (s.val : Set (Vec r)) :=
    Submodule.sum_mem _ fun _ hv => Submodule.subset_span hv
  have hh : (M : ℤ) ∣ w.ht (D.inside s) := by
    rw [inside,map_sum]
    exact Finset.dvd_sum fun v hv => (D.level s v hv).2.2
  obtain ⟨k,hk,hm⟩ := hN.dilate_mem
  have hd' : (M : ℤ) ∣ w.ht (N • D.inside s + x) := by
    rw [map_add,map_smul,smul_eq_mul]
    exact dvd_add (dvd_mul_of_dvd_right hh N) hd
  exact (Submodule.add_mem_iff_right _ (Submodule.smul_mem _ N hi)).mp
    (D.saturated s _ hd' k hk hm)

theorem span (x : Vec r) (hd : (M : ℤ) ∣ w.ht x) :
    x ∈ Submodule.span ℤ (s.val : Set (Vec r)) := by
  refine D.saturated s x hd M (by exact_mod_cast D.pos.ne') ?_
  rw [← expand_vec x,Finset.smul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [smul_comm]
  apply Submodule.smul_mem
  apply D.span_nonneg
  · apply smul_nonneg (by positivity : (0:ℤ) ≤ M)
    intro j; change 0 ≤ axis i j
    simp [axis_apply];split <;> norm_num
  rw [map_smul,smul_eq_mul]
  exact dvd_mul_right _ _

/-- Covering the nonnegative orthant forces each old coordinate ray
to occur. This also locates a chart over a given one-branch point. -/
theorem axis_ray (i : Idx r) :
    ∃ t : D.tops, ∃ v : t.val, 0 < v.val i ∧ ∀ j, j ≠ i → v.val j = 0 := by
  have hi : 0 ≤ axis i := by
    intro j; change 0 ≤ axis i j
    simp [axis_apply];split <;> norm_num
  obtain ⟨t,k,hk,a,ha,h⟩ := D.cover (axis i) hi
  have hk' := congrFun h i
  simp only [Pi.smul_apply,axis_self,smul_eq_mul,mul_one,Finset.sum_apply] at hk'
  have hp : ∃ v ∈ t.val, 0 < a v * v i := by
    by_contra! hn
    exact hk.not_ge (hk'.trans_le (Finset.sum_nonpos hn))
  obtain ⟨v,hv,hp⟩ := hp
  have hv' : 0 < a v := (ha v hv).lt_of_ne fun h => hp.ne (by rw [← h,zero_mul])
  have hz (j : Idx r) (hji : j ≠ i) : v j = 0 := by
    have he := congrFun h j
    simp only [Pi.smul_apply,smul_eq_mul,axis_apply,Finset.sum_apply,hji,
      ↓reduceIte,mul_zero] at he
    have hs := Finset.single_le_sum (f := fun u => a u * u j)
      (fun u hu => mul_nonneg (ha u hu) ((D.level t u hu).1 j)) hv
    exact le_antisymm (nonpos_of_mul_nonpos_right (hs.trans_eq he.symm) hv')
      ((D.level t v hv).1 j)
  exact ⟨t,⟨v,hv⟩,pos_of_mul_pos_right hp hv'.le,hz⟩

/-- In particular the degree of the base change is divisible by *each*
old multiplicity, including an exceptional multiplicity. -/
theorem dvd (hred : ∀ t : D.tops, ∀ v ∈ t.val, w.ht v = (M : ℤ)) (i : Idx r) :
    w.m i ∣ M := by
  obtain ⟨t,⟨v,hv⟩,_,hz⟩ := D.axis_ray i
  have hh := hred t v hv
  rw [Weight.ht,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_eq_single i] at hh
  · exact Int.natCast_dvd_natCast.mp ⟨v i,hh.symm⟩
  · intro j hj; simp [show v j = 0 from hz j hj]

end Cells

end UniformSkoda.Toroidal
