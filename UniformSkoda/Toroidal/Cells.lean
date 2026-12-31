module

public import UniformSkoda.Toroidal.Cone

/-!
# Maximal cells and their supporting forms

The same data also describe the ordinary blowup before the ramified
base change. For that subdivision the heights need not be one.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Desingularization.SemistableReduction KnudsenMumfordWaterman

variable {r M : ℕ} {w : Weight r}

structure Cells (w : Weight r) (M : ℕ) where
  pos : 0 < M
  tops : Finset (Finset (Vec r))
  cover : ∀ x : Vec r, 0 ≤ x → ∃ s : tops, Cone s.val x
  level : ∀ s : tops, ∀ v ∈ s.val, 0 ≤ v ∧ 0 < w.ht v ∧ (M : ℤ) ∣ w.ht v
  independent : ∀ s : tops, LinearIndependent ℤ (fun i : s.val => (i.val : Vec r))
  saturated : ∀ s : tops, ∀ x : Vec r, (M : ℤ) ∣ w.ht x →
    ∀ k : ℤ, k ≠ 0 → k • x ∈ Submodule.span ℤ (s.val : Set (Vec r)) →
      x ∈ Submodule.span ℤ (s.val : Set (Vec r))
  height : Vec r → ℤ
  slope : tops → Word r
  onCell : ∀ s : tops, ∀ v ∈ s.val, slope s v = height v
  offCell : ∀ s t : tops, ∀ v ∈ t.val, v ∉ s.val → height v < slope s v
  maximal : ∀ s t : tops, s.val ⊆ t.val → s = t

namespace Weight

/-- A fixed finite base change makes every primitive ray have height one. -/
theorem semistable_cells (w : Weight r) :
    ∃ M : ℕ, ∃ D : Cells w M, ∀ s : D.tops, ∀ v ∈ s.val, w.ht v = (M : ℤ) := by
  obtain ⟨M,T,ω,hM,ht,hω⟩ := w.triangulate
  let P := T.filter fun s => ∀ t ∈ T, s ⊆ t → t = s
  have hp (s : P) : s.val ∈ T ∧ ∀ t ∈ T, s.val ⊆ t → t = s.val :=
    Finset.mem_filter.mp s.property
  have hc (x : Vec r) (hx : 0 ≤ x) : ∃ s : P, Cone s.val x := by
    obtain ⟨s,hs,he⟩ := ht.2.2.1 _ (rational_axes hx)
    let R := T.filter fun t => s ⊆ t
    obtain ⟨u,hu,hm⟩ := Finset.exists_max_image R Finset.card
      ⟨s,Finset.mem_filter.mpr ⟨hs,Finset.Subset.rfl⟩⟩
    obtain ⟨hu',hu''⟩ := Finset.mem_filter.mp hu
    have hm' : u ∈ P := Finset.mem_filter.mpr ⟨hu',fun t h h' =>
      (Finset.eq_of_subset_of_card_le h' (hm t
        (Finset.mem_filter.mpr ⟨h,hu''.trans h'⟩))).symm⟩
    exact ⟨⟨u,hm'⟩,(of_rational he).mono hu''⟩
  choose m hm he using fun s : P => hω s.val (hp s).1 (hp s).2
  have hF (s : P) := ht.2.1 s.val (hp s).1
  have hw (s : P) : ∀ v ∈ s.val, w.ht v = (M : ℤ) := (hF s).2.1
  refine ⟨M,⟨hM,P,hc,?_,fun s => (hF s).2.2.1,?_,ω,fun s => (m s).toIntLinearMap,
    hm,fun s t => he s _ (hp t).1,?_⟩,hw⟩
  · intro s v hv
    rw [hw s v hv]
    exact ⟨of_orthant ((hF s).1 v hv),by exact_mod_cast hM,dvd_refl _⟩
  · exact fun s x hx k => (hF s).2.2.2 x k hx
  · exact fun s t h => Subtype.ext ((hp s).2 _ (hp t).1 h).symm

end Weight

namespace Cells

variable (D : Cells w M) (s t : D.tops)

theorem ge (v : Vec r) (hv : v ∈ t.val) : D.slope t v ≤ D.slope s v := by
  rw [D.onCell t v hv]
  by_cases h : v ∈ s.val
  · exact (D.onCell _ v h).ge
  exact (D.offCell _ _ v hv h).le

theorem ge_cone {x : Vec r} (hx : Cone t.val x) : D.slope t x ≤ D.slope s x :=
  hx.le (D.ge _ _)

@[expose] def inside := ∑ v ∈ s.val, v

theorem inside_nonneg : 0 ≤ D.inside s :=
  Finset.sum_nonneg fun v hv => (D.level s v hv).1

theorem inside_strict (h : s ≠ t) : D.slope s (D.inside s) < D.slope t (D.inside s) := by
  unfold inside
  rw [map_sum,map_sum]
  have hh : ¬s.val ⊆ t.val := mt (D.maximal _ _) h
  obtain ⟨v,hv,he⟩ := Finset.not_subset.mp hh
  exact Finset.sum_lt_sum (D.ge _ _) ⟨v,hv,by
    rw [D.onCell s v hv]
    exact D.offCell _ _ v hv he⟩

end Cells

end UniformSkoda.Toroidal
