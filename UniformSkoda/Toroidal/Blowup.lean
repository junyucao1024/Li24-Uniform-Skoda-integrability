module

public import UniformSkoda.Toroidal.Star
public import UniformSkoda.Toroidal.Normalization

/-!
# The ordinary blowup charts and their exceptional valuation
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Desingularization.SemistableReduction KnudsenMumfordWaterman

variable {r : ℕ}

namespace Crossing

variable (J : Crossing r) (w : Weight r) (s : (J.blowup w).tops)

theorem in_chart (s : J.tops) {v : Vec r} :
    v ∈ s.val ↔ v = J.exceptional ∨ ∃ i, i ≠ (J.pivot s).val ∧ v = axis i :=
  (show v ∈ s.val ↔ v ∈ J.cell (J.pivot s) by rw [cell_pivot]).trans (J.mem_cell _)

@[expose] def exc (s : J.tops) : s.val := ⟨J.exceptional,(J.in_chart _).mpr (.inl rfl)⟩

@[expose] def strict (s : J.tops) (i : Idx r) (h : i ≠ (J.pivot s).val) : s.val :=
  ⟨axis i,(J.in_chart _).mpr (.inr ⟨_,h,rfl⟩)⟩

theorem proj_pivot (y : (J.blowup w).Affine s) :
    (J.blowup w).project s y (J.pivot s).val = y (J.exc s) := by
  rw [Cells.project_apply,Fintype.prod_eq_single (J.exc s)]
  · simp [exc,(J.pivot s).property]
  intro i hi
  rcases (J.in_chart s).mp i.property with h|⟨k,hk,h⟩
  · exact (hi (Subtype.ext h)).elim
  simp [h,axis_apply,Ne.symm hk]

theorem proj_strict (y : (J.blowup w).Affine s) (i : Idx r) (hi : i ≠ (J.pivot s).val) :
    (J.blowup w).project s y i =
      (if i ∈ J.labels then y (J.exc s) else 1) * y (J.strict s i hi) := by
  have hn : J.strict s i hi ≠ J.exc s := fun h => J.axis_ne _ hi (congrArg Subtype.val h)
  rw [Cells.project_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ (J.exc s)),
    Finset.prod_eq_single_of_mem (J.strict s i hi) (Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩)]
  · by_cases h : i ∈ J.labels <;> simp [exc,strict,h]
  intro j hj hji
  rcases (J.in_chart s).mp j.property with h|⟨k,_,h⟩
  · exact ((Finset.mem_erase.mp hj).1 (Subtype.ext h)).elim
  have h' : i ≠ k := fun he => hji (Subtype.ext (h.trans (congrArg axis he.symm)))
  simp [h,axis_apply,h']

theorem exceptional_order (h : ∀ i ∈ J.labels, w.m i = 1) :
    (J.blowup w).order s (J.exc s) = J.labels.card := by
  simp [Cells.order,exc,J.reduced_multiplicity h]

theorem strict_order (i : Idx r) (hi : i ≠ (J.pivot s).val) :
    (J.blowup w).order s (J.strict s i hi) = w.m i := by
  simp [Cells.order,strict]

theorem parameter_eq (y : (J.blowup w).Affine s) :
    (J.blowup w).parameter s y = w.prod ((J.blowup w).project s y) := by
  rw [Cells.equation,pow_one]

/-- At a point of the exceptional torus the original equations in
the centre are comparable pairwise, even across the divisor. -/
theorem chart_ratio (i : Idx r) (hi : i ∈ J.labels) :
    ∃ z : (J.blowup w).Affine s → ℂ, (z = (fun _ => 1) ∨
        ∃ h, z = fun u => u (J.strict s i h)) ∧
      ∀ y, (J.blowup w).project s y i = y (J.exc s) * z y := by
  by_cases h : i = (J.pivot s).val
  · exact ⟨fun _ => 1,.inl rfl,fun y => by rw [h,J.proj_pivot,mul_one]⟩
  exact ⟨_,.inr ⟨h,rfl⟩,fun y => by rw [J.proj_strict w s y i h,ite_eq_left hi]⟩

end Crossing

end UniformSkoda.Toroidal
