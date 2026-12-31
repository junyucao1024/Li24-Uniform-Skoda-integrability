module

public import UniformSkoda.Toroidal.Weights
public import Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman

/-!
# A coherent triangulation of the weighted orthant

Use every coordinate face of one orthant, including faces which do not
meet the given family. The construction will be restricted to the family
only after the normalized monomials have been chosen.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Desingularization.SemistableReduction KnudsenMumfordWaterman

variable {r : ℕ}

theorem face_of_subset {s t : Finset (Vec r)} (hs : s ⊆ t) (ht : t ⊆ axes r) :
    IsFaceOf s t := by
  let u : Word r := ∑ i : Idx r, if axis i ∈ s then 0 else coord i
  have hu (i : Idx r) : u (axis i) = if axis i ∈ s then 0 else 1 := by
    simp only [u, LinearMap.sum_apply]
    rw [Fintype.sum_eq_single i]
    · split <;> simp
    · intro j hj
      split <;> simp [axis_apply,hj]
  refine ⟨u.toAddMonoidHom, ?_, ?_⟩
  · intro v hv
    obtain ⟨i,rfl⟩ := mem_axes.mp (ht hv)
    change 0 ≤ u (axis i)
    rw [hu]
    split <;> norm_num
  intro v
  by_cases hv : v ∈ t
  · obtain ⟨i,rfl⟩ := mem_axes.mp (ht hv)
    change axis i ∈ s ↔ axis i ∈ t ∧ u (axis i) = 0
    simp [hu,hv]
  exact iff_of_false (fun h => hv (hs h)) (fun h => hv h.1)

theorem subset_of_face {s t : Finset (Vec r)} (h : IsFaceOf s t) : s ⊆ t :=
  fun a ha => ((h.choose_spec.2 a).mp ha).1

namespace Weight

variable (w : Weight r)

/-- The dilation is chosen before choosing the local chart. -/
theorem triangulate : ∃ (M : ℕ) (T : Finset (Finset (Vec r))) (ω : Vec r → ℤ),
    0 < M ∧ IsUnimodularTriangulation (axes r) w.ht.toAddMonoidHom M T ∧
      IsStrictlyConcaveOn T ω := by
  let P := (axes r).powerset
  let f := (Fintype.equivFin P).symm
  let V := fun i => (f i).val
  have hv (i) : V i ⊆ axes r := Finset.mem_powerset.mp (f i).property
  have hh : IsConicalPolyhedralComplex (Fintype.card P) (fun _ => r + 1) V
      (fun _ => w.ht.toAddMonoidHom) (fun i j => V i ⊆ V j)
      (fun _ _ => AddMonoidHom.id _) := by
    refine ⟨?_,fun _ _ _ => Function.injective_id,?_,?_,fun _ _ _ _ _ => rfl,?_,?_,?_⟩
    · intro i v h
      obtain ⟨j,rfl⟩ := mem_axes.mp (hv i h)
      change 0 < w.ht (axis j)
      rw [ht_axis]
      exact_mod_cast w.pos j
    · exact fun _ _ _ x _ _ _ => ⟨x,rfl⟩
    · intro j i h
      simpa only [AddMonoidHom.coe_id,Finset.image_id] using face_of_subset h (hv i)
    · intro i W _ hw
      let a : P := ⟨W,Finset.mem_powerset.mpr ((subset_of_face hw).trans (hv i))⟩
      have ha : V (f.symm a) = W := by simp [V,a]
      refine ⟨f.symm a,ha.le.trans (subset_of_face hw),?_⟩
      simpa using ha
    · intro j k i _ _ he
      apply f.injective
      apply Subtype.ext
      change V j = V k
      simpa using he
    · exact fun _ _ _ hj hi => ⟨hj.trans hi,fun _ _ => rfl⟩
  obtain ⟨M,T,ω,hM,h,h',_⟩ :=
    RationalConeComplexes.knudsenMumfordWaterman _ _ _ _ _ _ hh
  let a : P := ⟨axes r,Finset.mem_powerset.mpr Finset.Subset.rfl⟩
  have ha : V (f.symm a) = axes r := by simp [V,a]
  exact ⟨M,_,_,hM,ha ▸ h (f.symm a),h' (f.symm a)⟩

end Weight

end UniformSkoda.Toroidal
