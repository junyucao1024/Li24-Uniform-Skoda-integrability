module

public import UniformSkoda.Toroidal.Span

/-!
# Unimodular charts over the ramified base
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

@[expose] def order (i : s.val) : ℤ := w.ht i.val / M

theorem mul_order (i : s.val) : (M : ℤ) * D.order s i = w.ht i.val :=
  Int.mul_ediv_cancel' (D.level s _ i.property).2.2

theorem order_pos (i : s.val) : 0 < D.order s i := by
  have h := (D.level s _ i.property).2.1
  rw [← D.mul_order s i] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem order_one (hred : ∀ t : D.tops, ∀ v ∈ t.val, w.ht v = (M : ℤ))
    (i : s.val) : D.order s i = 1 := by
  have hM := D.pos
  rw [order,hred s _ i.property,Int.ediv_self (by positivity : (M : ℤ) ≠ 0)]

@[expose] def lifted (i : s.val) : Vec r := (w.lift i.val _ (D.mul_order s i).symm).choose

@[simp] theorem expand_lifted (i : s.val) : w.expand M (D.lifted s i) = i.val :=
  (w.lift i.val _ (D.mul_order s i).symm).choose_spec.1

@[simp] theorem lifted_zero (i : s.val) : D.lifted s i 0 = D.order s i :=
  (w.lift i.val _ (D.mul_order s i).symm).choose_spec.2

theorem lifted_apply (i : s.val) {j : Idx r} (hj : j ≠ 0) : D.lifted s i j = i.val j := by
  rw [← w.expand_apply M (D.lifted s i) hj,D.expand_lifted]

theorem lifted_eq (t : D.tops) (i : s.val) (j : t.val) (h : i.val = j.val) :
    D.lifted s i = D.lifted t j :=
  w.expand_inj D.pos (by rw [D.expand_lifted,D.expand_lifted,h])

theorem lifted_comp : (w.expand M) ∘ D.lifted s = fun i : s.val => i.val :=
  funext (D.expand_lifted s)

theorem lifted_independent : LinearIndependent ℤ (D.lifted s) :=
  LinearIndependent.of_comp (w.expand M) (by rw [D.lifted_comp]; exact D.independent s)

theorem lifted_span : ⊤ ≤ Submodule.span ℤ (range (D.lifted s)) := by
  intro x _
  have h : w.expand M x ∈ Submodule.map (w.expand M)
      (Submodule.span ℤ (range (D.lifted s))) := by
    rw [Submodule.map_span,← range_comp,D.lifted_comp,show (range fun i : s.val => i.val) = (s.val : Set (Vec r)) from
      Subtype.range_val]
    apply D.span s
    rw [Weight.ht_expand]
    exact dvd_mul_right _ _
  obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp h
  rwa [← w.expand_inj D.pos he]

@[expose] def basis : Module.Basis s.val ℤ (Vec r) :=
  Module.Basis.mk (D.lifted_independent s) (D.lifted_span s)

@[simp] theorem basis_apply (i : s.val) : D.basis s i = D.lifted s i :=
  Module.Basis.mk_apply _ _ i

@[expose] def dual (i : s.val) : Word r := (D.basis s).coord i

theorem dual_eval (i j : s.val) : D.dual s i (D.lifted s j) = if j = i then 1 else 0 := by
  rw [dual,Module.Basis.coord_apply,← D.basis_apply s j,Module.Basis.repr_self,
    Finsupp.single_apply]
  simp only [eq_comm (a := i)]

theorem decompose (x : Vec r) : (∑ i : s.val, D.dual s i x • D.lifted s i) = x := by
  simpa only [dual,Module.Basis.coord_apply,basis_apply] using (D.basis s).sum_repr x

theorem decompose_word (a : Word r) :
    (∑ i : s.val, a (D.lifted s i) • D.dual s i) = a := by
  apply (D.basis s).ext
  intro j
  simp [LinearMap.sum_apply,dual_eval]

end Cells

end UniformSkoda.Toroidal
