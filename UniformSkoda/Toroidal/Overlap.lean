module

public import UniformSkoda.Toroidal.Local

/-!
# Independence of chart and of the smooth cutoffs

On an overlap the change of row multiplies each character by a unit.
The zero coordinates are precisely the rays of the common face passing
through the point.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open MatrixBox

variable {r M : ℕ} {w : Weight r}

theorem analytic_charVal {z : Tuple r} (hz : ∀ i, z i ≠ 0) (a : Word r) :
    AnalyticAt ℂ (fun u : Tuple r => charVal u a) z := by
  suffices h : ∀ t : Finset (Idx r), AnalyticAt ℂ
      (fun u : Tuple r => ∏ i ∈ t, u i ^ a (axis i)) z from h _
  intro t
  induction t using Finset.induction_on with
  | empty => simp [analyticAt_const]
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    have he : AnalyticAt ℂ (fun u : Tuple r => u i) z :=
      (ContinuousLinearMap.proj i : Tuple r →L[ℂ] ℂ).analyticAt z
    exact (he.zpow (n := a (axis i)) (hz i)).mul ih

namespace Cells

variable (D : Cells w M) (s t : D.tops) (y : D.Affine s)

theorem common_face (hn : D.ratio s y ⟨t,none⟩ ≠ 0) (i : s.val) (hi : y i = 0) :
    i.val ∈ t.val := by
  apply (D.power_eq_zero s t i).mp
  by_contra h
  exact hn (Finset.prod_eq_zero (Finset.mem_univ i)
    (show y i ^ D.power s ⟨t,none⟩ i = 0 by rw [hi,zero_pow h]))

theorem common_zero (hn : D.ratio s y ⟨t,none⟩ ≠ 0) (j : t.val) :
    D.ratio s y ⟨t,some j⟩ = 0 ↔ ∃ i : s.val, i.val = j.val ∧ y i = 0 := by
  rw [ratio_apply,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i,_,hi⟩
    have hz : y i = 0 := by_contra fun h => pow_ne_zero _ h hi
    rw [D.power_of_mem s t _ i (D.common_face s t y hn i hz)] at hi
    exact ⟨i,by by_contra h; simp [h] at hi,hz⟩
  rintro ⟨i,he,hz⟩
  refine ⟨i,Finset.mem_univ _,?_⟩
  rw [D.power_of_mem s t _ i (D.common_face s t y hn i hz),ite_eq_left he,pow_one,hz]

end Cells

variable {X B : Type*} [MetricSpace X]

namespace Frames

variable (F : Frames X B w) (D : Cells w M) [Fintype B]
  {q : F.Space D} {b c : B} {s t : D.tops}

theorem key_ne (h : q.val ∈ F.patch D b s) (h' : q.val ∈ F.patch D c t) :
    F.row D b s q.val.1 (readChart D b s q.val) (key D c t) ≠ 0 := by
  apply (diag_iff _ _).mp
  have hp := F.plot_read D q.property h
  exact (congrArg (fun p => p.2.2 (key D c t) (key D c t)) hp).trans_ne h'.2

theorem ratio_ne (h : q.val ∈ F.patch D b s) (h' : q.val ∈ F.patch D c t) :
    D.ratio s (readChart D b s q.val) ⟨t,none⟩ ≠ 0 := right_ne_zero_of_mul (F.key_ne D h h')

theorem changes (h : q.val ∈ F.patch D b s) (h' : q.val ∈ F.patch D c t) (j : t.val) :
    readChart D c t q.val j = charVal (F.unit b c q.val.1) (D.dual t j) *
      D.ratio s (readChart D b s q.val) ⟨t,some j⟩ /
        D.ratio s (readChart D b s q.val) ⟨t,none⟩ := by
  let y := readChart D b s q.val
  let x := q.val.1
  have hn := F.unit_ne _ _ _ h.1 h'.1
  have hx : F.ρ c x ≠ 0 := h'.1
  have h₀ := charVal_ne hn (D.base t)
  have h₁ := F.ratio_ne D h h'
  have e : readChart D c t q.val j = F.row D b s x y (c,⟨t,some j⟩) /
      F.row D b s x y (key D c t) := by
    exact (congrArg (fun p => readChart D c t p j)
      (F.plot_read D q.property h).symm).trans (read_line (F.key_ne D h h') _)
  rw [e]
  simp only [row,key,weight,Cells.word_some,Cells.word_none,x,y,charVal_add hn]
  have hc := h'.1
  field_simp

theorem zero_change (h : q.val ∈ F.patch D b s) (h' : q.val ∈ F.patch D c t) (j : t.val) :
    readChart D c t q.val j = 0 ↔
      ∃ i : s.val, i.val = j.val ∧ readChart D b s q.val i = 0 := by
  rw [F.changes D h h' j,div_eq_zero_iff,mul_eq_zero]
  simp [F.ratio_ne D h h',charVal_ne (F.unit_ne _ _ _ h.1 h'.1),
    D.common_zero s t _ (F.ratio_ne D h h')]

end Frames

end UniformSkoda.Toroidal
