module

public import UniformSkoda.Toroidal.Cells

/-!
# Star subdivision at the intersection of the chosen components

In the chart of the blowup in which the j-th normal equation generates
the ideal, the other normal equations in the centre are divided by it.
The new ray is the sum of the old rays.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Desingularization.SemistableReduction KnudsenMumfordWaterman

variable {r : ℕ}

structure Crossing (r : ℕ) where
  labels : Finset (Idx r)
  ne : labels.Nonempty
  unit : 0 ∉ labels

namespace Crossing

variable (J : Crossing r) (j : J.labels)

@[expose] def exceptional : Vec r := ∑ i ∈ J.labels, axis i

@[simp] theorem exceptional_apply (i : Idx r) :
    J.exceptional i = if i ∈ J.labels then 1 else 0 := by
  simp [exceptional,Finset.sum_apply,axis_apply]

theorem multiplicity (w : Weight r) :
    w.ht J.exceptional = ∑ i ∈ J.labels, (w.m i : ℤ) := by simp [exceptional]

theorem reduced_multiplicity {w : Weight r} (h : ∀ i ∈ J.labels, w.m i = 1) :
    w.ht J.exceptional = J.labels.card := by
  rw [multiplicity]
  simp [Finset.sum_congr (s₁ := J.labels) rfl (show ∀ i ∈ J.labels, (w.m i : ℤ) = 1
    from fun i hi => by rw [h i hi];rfl)]

@[expose] def cell : Finset (Vec r) :=
  insert J.exceptional ((Finset.univ.erase j.val).image axis)

theorem mem_cell {v : Vec r} :
    v ∈ J.cell j ↔ v = J.exceptional ∨ ∃ i, i ≠ j.val ∧ v = axis i := by
  simp [cell,eq_comm (a := v)]

theorem axis_ne {i : Idx r} (hi : i ≠ j.val) : axis i ≠ J.exceptional := by
  intro h
  have he := congrFun h j.val
  simp [axis_apply,Ne.symm hi,j.property] at he

@[simp] theorem centre_mem : J.exceptional ∈ J.cell j := (J.mem_cell j).mpr (.inl rfl)

theorem cell_eq {k : J.labels} (h : J.cell j ⊆ J.cell k) : j = k := by
  by_contra ne
  have hn : k.val ≠ j.val := fun he => ne (Subtype.ext he.symm)
  rcases (J.mem_cell k).mp (h ((J.mem_cell j).mpr (.inr ⟨_,hn,rfl⟩))) with he|⟨i,hi,he⟩
  · exact J.axis_ne j hn he
  exact hi (axis_inj he.symm)

/-- Dual coordinate defining the ordinary blowup chart. -/
@[expose] def quotient (i : Idx r) : Word r :=
  if i ∈ J.labels then coord i - coord j.val else coord i

theorem quotient_exceptional (i : Idx r) :
    J.quotient j i J.exceptional = 0 := by
  by_cases hi : i ∈ J.labels <;> simp [quotient,hi,j.property]

theorem quotient_axis (i k : Idx r) (hk : k ≠ j.val) :
    J.quotient j i (axis k) = if i = k then 1 else 0 := by
  unfold quotient
  split <;> simp [axis_apply,Ne.symm hk]

theorem exists_dual (v : Vec r) (hv : v ∈ J.cell j) :
    ∃ a : Word r, ∀ u ∈ J.cell j, a u = if u = v then 1 else 0 := by
  rcases (J.mem_cell j).mp hv with rfl|⟨i,hi,rfl⟩
  · refine ⟨coord j.val,?_⟩
    intro u hu
    rcases (J.mem_cell j).mp hu with rfl|⟨k,hk,rfl⟩
    · simp [j.property]
    simp [J.axis_ne j hk,axis_apply,Ne.symm hk]
  refine ⟨J.quotient j i,?_⟩
  intro u hu
  rcases (J.mem_cell j).mp hu with rfl|⟨k,hk,rfl⟩
  · simp [quotient_exceptional,(J.axis_ne j hi).symm]
  simp [quotient_axis _ _ _ _ hk,axis_inj.eq_iff,eq_comm]

theorem independent : LinearIndependent ℤ (fun i : J.cell j => (i.val : Vec r)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g he i
  obtain ⟨a,ha⟩ := J.exists_dual j i.val i.property
  have h := congrArg a he
  rw [map_sum,map_zero,Fintype.sum_eq_single i] at h
  · rw [map_smul,ha _ i.property,ite_eq_left rfl,smul_eq_mul,mul_one] at h
    exact h
  intro k hk
  rw [map_smul,ha _ k.property,ite_eq_right (fun h => hk (Subtype.ext h)),smul_zero]

@[expose] def coefficient (x v : Vec r) : ℤ :=
  if v = J.exceptional then x j.val else ∑ i, v i * J.quotient j i x

@[simp] theorem coefficient_exceptional (x : Vec r) :
    J.coefficient j x J.exceptional = x j.val := by simp [coefficient]

theorem coefficient_axis (x : Vec r) (i : Idx r) (hi : i ≠ j.val) :
    J.coefficient j x (axis i) = J.quotient j i x := by
  simp [coefficient,J.axis_ne j hi,axis_apply]

theorem decompose (x : Vec r) :
    (∑ v ∈ J.cell j, J.coefficient j x v • v) = x := by
  have h : J.exceptional ∉ (Finset.univ.erase j.val).image axis := by
    rintro he
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp he
    exact J.axis_ne j (Finset.mem_erase.mp hi).1 he
  rw [cell,Finset.sum_insert h,Finset.sum_image axis_inj.injOn,coefficient_exceptional]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,axis_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_erase,Finset.mem_univ,
    and_true,exceptional_apply]
  by_cases hi : i = j.val
  · simp [hi,j.property]
  by_cases h' : i ∈ J.labels <;> simp [hi,J.coefficient_axis j _ _ hi,quotient,h']

theorem cone (x : Vec r) (hx : 0 ≤ x) (hmin : ∀ i ∈ J.labels, x j.val ≤ x i) :
    Cone (J.cell j) x := by
  refine ⟨1,one_pos,J.coefficient j x,?_,by rw [one_smul,J.decompose]⟩
  intro v hv
  rcases (J.mem_cell j).mp hv with rfl|⟨i,hi,rfl⟩
  · rw [coefficient_exceptional]; exact hx _
  rw [J.coefficient_axis j x i hi,quotient]
  split
  · exact sub_nonneg.mpr (hmin i ‹_›)
  exact hx _

@[expose] def tops : Finset (Finset (Vec r)) := Finset.univ.image J.cell

theorem exists_pivot (s : J.tops) : ∃ k : J.labels, J.cell k = s.val :=
  let ⟨k,_,h⟩ := Finset.mem_image.mp s.property
  ⟨k,h⟩

@[expose] def pivot (s : J.tops) : J.labels := (J.exists_pivot s).choose

@[simp] theorem cell_pivot (s : J.tops) : J.cell (J.pivot s) = s.val :=
  (J.exists_pivot s).choose_spec

theorem pivot_cell (h : J.cell j ∈ J.tops) :
    J.pivot ⟨J.cell j,h⟩ = j := J.cell_eq _ (J.cell_pivot ⟨J.cell j,h⟩).le

theorem ht_pos (w : Weight r) : 0 < w.ht J.exceptional := by
  rw [multiplicity]
  exact Finset.sum_pos (fun i _ => by exact_mod_cast w.pos i) J.ne

/-- Coherent fan of the ordinary blowup. The base is unchanged. -/
@[expose] def blowup (w : Weight r) : Cells w 1 where
  pos := one_pos
  tops := J.tops
  cover x hx := by
    obtain ⟨i,hi,h⟩ := Finset.exists_min_image J.labels x J.ne
    let k : J.labels := ⟨i,hi⟩
    exact ⟨⟨J.cell k,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩,J.cone k x hx h⟩
  level s v hv := by
    rw [← J.cell_pivot s] at hv
    refine ⟨?_,?_,by simp⟩
    · intro i
      change 0 ≤ v i
      rcases (J.mem_cell _).mp hv with rfl|⟨k,_,rfl⟩ <;>
        simp [axis_apply] <;> split <;> norm_num
    rcases (J.mem_cell _).mp hv with rfl|⟨k,_,rfl⟩
    · exact J.ht_pos w
    rw [Weight.ht_axis]
    exact_mod_cast w.pos _
  independent s := by
    rw [← J.cell_pivot s]
    exact J.independent _
  saturated s x _ _ _ _ := by
    rw [← J.cell_pivot s]
    rw [← J.decompose (J.pivot s) x]
    exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span hv)
  height v := if v = J.exceptional then 1 else 0
  slope s := coord (J.pivot s).val
  onCell s v hv := by
    rw [← J.cell_pivot s] at hv
    rcases (J.mem_cell _).mp hv with rfl|⟨k,hk,rfl⟩
    · simp [(J.pivot s).property]
    simp [axis_apply,Ne.symm hk,J.axis_ne (J.pivot s) hk]
  offCell s t v hv hn := by
    rw [← J.cell_pivot t] at hv
    rw [← J.cell_pivot s] at hn
    rcases (J.mem_cell _).mp hv with rfl|⟨k,hk,rfl⟩
    · exact (hn (J.centre_mem _)).elim
    have he : k = (J.pivot s).val := by
      by_contra h
      exact hn ((J.mem_cell _).mpr (.inr ⟨_,h,rfl⟩))
    rw [ite_eq_right (J.axis_ne (J.pivot t) hk),coord_apply,he,axis_self]
    exact one_pos
  maximal s t h := by
    rw [← J.cell_pivot s,← J.cell_pivot t] at h
    exact Subtype.ext (by rw [← J.cell_pivot s,← J.cell_pivot t,J.cell_eq _ h])

end Crossing

end UniformSkoda.Toroidal
