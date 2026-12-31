module

public import UniformSkoda.Toroidal.Basis

/-!
# A finite projective system of monomials

Multiply the supporting forms by one large integer before taking their
first lattice neighbours. In the chart of one supporting monomial all
ratios are regular, and those of its neighbours are the chart coordinates.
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

/-- The section at a vertex of the polytope and its first neighbours. -/
abbrev Section := (t : D.tops) × Option t.val
abbrev Ray := (t : D.tops) × t.val

@[expose] def scale : ℤ :=
  1 + ∑ a : D.Ray, ∑ b : D.Ray, |D.dual a.1 a.2 (D.lifted b.1 b.2)|

theorem scale_gt (t : D.tops) (i : s.val) (j : t.val) :
    |D.dual s i (D.lifted t j)| < D.scale := by
  let a : D.Ray := ⟨s,i⟩
  let b : D.Ray := ⟨t,j⟩
  let f (u v : D.Ray) := |D.dual u.1 u.2 (D.lifted v.1 v.2)|
  have ha : f a b ≤ ∑ u, ∑ v, f u v := by
    refine le_trans (Finset.single_le_sum (f := f a) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b)) ?_
    exact Finset.single_le_sum (f := fun u => ∑ v, f u v)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  exact lt_add_of_pos_of_le one_pos ha

theorem scale_pos : 0 < D.scale := by
  exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg
    fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

@[expose] def base : Word r := D.scale • (D.slope s).comp (w.expand M)

@[expose] def word (a : D.Section) : Word r :=
  D.base a.1 + a.2.elim 0 (D.dual a.1)

@[simp] theorem word_none : D.word ⟨s,none⟩ = D.base s := add_zero _
@[simp] theorem word_some (i : s.val) : D.word ⟨s,some i⟩ = D.base s + D.dual s i := rfl

@[simp] theorem base_eval (t : D.tops) (j : t.val) :
    D.base s (D.lifted t j) = D.scale * D.slope s j.val := by
  simp [base]

theorem gap (t : D.tops) (j : t.val) (hj : j.val ∉ s.val) :
    D.base t (D.lifted t j) + D.scale ≤ D.base s (D.lifted t j) := by
  rw [base_eval,base_eval,D.onCell t _ j.property,← mul_add_one]
  exact mul_le_mul_of_nonneg_left (show D.height j.val + 1 ≤ D.slope s j.val from
    D.offCell s t _ j.property hj) D.scale_pos.le

theorem base_eq (t : D.tops) (j : t.val) (hj : j.val ∈ s.val) :
    D.base s (D.lifted t j) = D.base t (D.lifted t j) := by
  rw [base_eval,base_eval,D.onCell s _ hj,D.onCell t _ j.property]

theorem word_ge (a : D.Section) (i : s.val) :
    D.base s (D.lifted s i) ≤ D.word a (D.lifted s i) := by
  obtain ⟨t,_|j⟩ := a
  · rw [word_none,base_eval,base_eval]
    exact mul_le_mul_of_nonneg_left (D.ge t s _ i.property) D.scale_pos.le
  rw [word_some,LinearMap.add_apply]
  by_cases h : i.val ∈ t.val
  · rw [D.base_eq t s i h]
    refine le_add_of_nonneg_right ?_
    rw [D.lifted_eq s t i ⟨i.val,h⟩ rfl,dual_eval]
    split <;> norm_num
  have h₁ := D.gap t s i h
  have h₂ := (abs_lt.mp (D.scale_gt t s j i)).1
  linarith

/-- Pole orders cancel in the chosen affine projective chart. -/
@[expose] def power (a : D.Section) (i : s.val) : ℕ :=
  ((D.word a - D.base s) (D.lifted s i)).toNat

@[simp] theorem power_int (a : D.Section) (i : s.val) :
    (D.power s a i : ℤ) = (D.word a - D.base s) (D.lifted s i) :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (D.word_ge s a i))

theorem power_eq_zero (t : D.tops) (i : s.val) :
    D.power s ⟨t,none⟩ i = 0 ↔ i.val ∈ t.val := by
  rw [← Nat.cast_inj (R := ℤ),power_int,LinearMap.sub_apply,word_none,
    Nat.cast_zero,sub_eq_zero]
  refine ⟨fun h => ?_,D.base_eq t s i⟩
  by_contra h'
  exact (lt_add_of_pos_right _ D.scale_pos).not_ge ((D.gap t s i h').trans_eq h)

theorem power_of_mem (t : D.tops) (j : t.val) (i : s.val) (hi : i.val ∈ t.val) :
    D.power s ⟨t,some j⟩ i = if i.val = j.val then 1 else 0 := by
  rw [power,LinearMap.sub_apply,word_some,LinearMap.add_apply,D.base_eq t s i hi,
    add_sub_cancel_left,D.lifted_eq s t i ⟨i.val,hi⟩ rfl,dual_eval]
  simp [Subtype.ext_iff]
  split <;> rfl

@[simp] theorem power_none (i : s.val) : D.power s ⟨s,none⟩ i = 0 :=
  (D.power_eq_zero s s i).mpr i.property

theorem power_some (i j : s.val) :
    D.power s ⟨s,some j⟩ i = if i = j then 1 else 0 := by
  simp only [D.power_of_mem s s j i i.property,Subtype.ext_iff]

end Cells

end UniformSkoda.Toroidal
