module

public import UniformSkoda.Toroidal.Equations
public import UniformSkoda.Toroidal.Blowup
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Points on the open stratum of a prescribed ray

Lift an auxiliary torus point and set just one affine coordinate to zero.
This works for the exceptional ray of a blowup and for the old coordinate
ray in a semistable subdivision.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Frames

variable {r M : ℕ} {w : Weight r}

namespace Cells

variable (D : Cells w M) (s : D.tops)

/-- The complementary torus coordinates are left nonzero. -/
theorem point_on_ray (v : s.val) (f : Tuple r)
    (h : ∀ j, f j = 0 ↔ 0 < v.val j) :
    ∃ y : D.Affine s, D.project s y = f ∧ (∀ u, y u = 0 ↔ u = v) ∧
      ∃ a : D.Affine s, (∀ i, f i = 0 → D.project s a i = 1) ∧
        y = Function.update a v 0 := by
  let g := fun j => if f j = 0 then (1 : ℂ) else f j
  have hg : ∀ j, g j ≠ 0 := by
    intro j
    unfold g
    split
    · exact one_ne_zero
    · assumption
  have hn : w.prod g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hg j)
  obtain ⟨τ,ht⟩ := IsAlgClosed.exists_pow_nat_eq (w.prod g) D.pos
  have hτ : τ ≠ 0 := fun he => hn (by rw [← ht,he,zero_pow D.pos.ne'])
  let a := D.torus s (input g τ)
  have ha : ∀ u, a u ≠ 0 := D.torus_ne s (input_ne hg hτ)
  let y := Function.update a v 0
  have hy : ∀ u, y u = 0 ↔ u = v := by
    intro u
    by_cases hu : u = v
    · simp [y,hu]
    simp [y,ha u,hu]
  refine ⟨y,?_,hy,a,fun i hi => ?_,rfl⟩
  case refine_2 =>
    exact (congrFun (D.project_torus s hτ ht.symm) i).trans (ite_eq_left hi)
  funext j
  by_cases hj : f j = 0
  · rw [hj]
    by_contra h'
    exact (h j |>.mp hj).ne' ((D.project_ne_iff s y j).mp h' v ((hy v).mpr rfl))
  have h₀ : v.val j = 0 := le_antisymm (not_lt.mp (mt (h j).mpr hj))
    ((D.level s _ v.property).1 j)
  have he : D.project s y j = D.project s a j := by
    rw [project_apply,project_apply]
    apply Finset.prod_congr rfl
    intro u _
    by_cases hu : u = v
    · simp [hu,h₀]
    rw [show y u = a u from Function.update_of_ne hu _ _]
  exact he.trans ((congrFun (D.project_torus s hτ ht.symm) j).trans (ite_eq_right hj))

end Cells

variable {X B : Type*} [MetricSpace X] [Fintype B] {F : Frames X B w}
  {d : ℕ} (A : Atlas F d) (D : Cells w M)

namespace Atlas

include A in
theorem realize {x : X} {b : B} (hb : F.ρ b x ≠ 0) (s : D.tops) (v : s.val)
    (h : ∀ j, F.f b x j = 0 ↔ 0 < v.val j) :
    ∃ q : F.Space D, F.down D q = x ∧
      (∀ u : Vec r, q ∈ F.divisor D u ↔ u = v.val) ∧ q.val ∈ F.patch D b s ∧
      ∃ a : D.Affine s, (∀ i, 0 < v.val i → D.project s a i = 1) ∧
        readChart D b s q.val = Function.update a v 0 := by
  obtain ⟨y,he,hy,a,ha,hv⟩ := D.point_on_ray s v _ h
  let q : F.Space D := ⟨F.plot D b s x y,A.plot_total D hb he.symm⟩
  have hq : q.val ∈ F.patch D b s := F.plot_mem D s hb y
  have hr : readChart D b s q.val = y := F.read_plot D s hb y
  refine ⟨q,rfl,fun u => ?_,hq,a,fun i hi => ha i ((h i).mpr hi),hr.trans hv⟩
  rw [F.in_divisor D hq u,hr]
  simp only [hy]
  exact ⟨by rintro ⟨i,rfl,rfl⟩; rfl, fun hu => ⟨v,hu.symm,rfl⟩⟩

end Atlas

theorem Frames.vanish (F : Frames X B w) {q : F.Space D} {b : B}
    (hb : F.ρ b (F.down D q) ≠ 0) {v : Vec r} (h : q ∈ F.divisor D v)
    {i : Idx r} (h0 : i ≠ 0) (hi : 0 < v i) : F.f b (F.down D q) i = 0 := by
  obtain ⟨c,s,hs,u,rfl,hu⟩ := h
  have hz : F.f c q.val.1 i = 0 := by
    rw [F.local_eq D q.property hs]
    exact by_contra fun hn => hi.ne' ((D.project_ne_iff s _ i).mp hn u hu)
  have he := congrFun (F.change c b _ hs.1 hb 1) i
  rw [Pi.mul_apply,input_of_ne _ _ h0,input_of_ne _ _ h0,hz,mul_zero] at he
  exact he

/-- In the chosen chart of the ordinary blowup all normal ratios are
one at the constructed point. -/
theorem Crossing.direction (J : Crossing r) (w : Weight r) (s : (J.blowup w).tops)
    {a y : (J.blowup w).Affine s}
    (ha : ∀ i, 0 < J.exceptional i → (J.blowup w).project s a i = 1)
    (hy : y = Function.update a (J.exc s) 0)
    (i : Idx r) (hi : i ∈ J.labels) :
    ∃ z : (J.blowup w).Affine s → ℂ, Continuous z ∧ z y = 1 ∧
      ∀ u, (J.blowup w).project s u i = u (J.exc s) * z u := by
  obtain ⟨z,hz,h⟩ := J.chart_ratio w s i hi
  have hp := ha _ (show 0 < J.exceptional (J.pivot s).val by simp [(J.pivot s).property])
  rw [J.proj_pivot] at hp
  have h₁ := ha i (by simp [hi])
  rw [h,hp,one_mul] at h₁
  refine ⟨z,?_,?_,h⟩
  · rcases hz with rfl|⟨_,rfl⟩
    · exact continuous_const
    exact continuous_apply _
  rcases hz with rfl|⟨hk,rfl⟩
  · rfl
  have hn : J.strict s i hk ≠ J.exc s :=
    fun he => J.axis_ne _ hk (congrArg Subtype.val he)
  subst y
  exact (Function.update_of_ne hn (0 : ℂ) a).trans h₁

end UniformSkoda.Toroidal
