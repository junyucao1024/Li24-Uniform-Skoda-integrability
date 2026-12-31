module

public import UniformSkoda.Polarization.Ratio

/-!
# Passing to a finite trivializing subcover

An ample bundle in local frames may be given with any number of
trivializations. Compactness gives a finite subcover. Restricting to
that subcover and gluing back give inverse operations on the sections
of every power. Both the nonvanishing open and the regular functions
given by ratios are preserved.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace UniformSkoda.Polarization.Bundle

variable {X : Scheme.{0}} {ι : Type} {m : ℕ} (L : Bundle X ι)

/-- A finite collection of the given trivializations covering the scheme. -/
structure Subcover where
  d : ℕ
  index : Fin d → ι
  cover : ⨆ j, L.U (index j) = ⊤

theorem exists_subcover [CompactSpace X] : Nonempty L.Subcover := by
  classical
  have hc : Set.univ ⊆ ⋃ i, (L.U i : Set X) := by
    intro x _
    have hx : x ∈ ⨆ i, L.U i := by rw [L.cover]; trivial
    exact Set.mem_iUnion.mpr (Opens.mem_iSup.mp hx)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i => (L.U i : Set X)) (fun i => (L.U i).isOpen) hc
  let e := Fintype.equivFin t
  refine ⟨Fintype.card t, fun j => (e.symm j).val, top_unique ?_⟩
  intro x _
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Opens.mem_iSup.mpr ⟨e ⟨i, hi⟩, by rw [e.symm_apply_apply]; exact hx⟩

variable {L}

/-- Choose a finite subcover using the compactness in ampleness. -/
@[expose] def Ample.subcover (h : L.Ample) : L.Subcover := by
  let : CompactSpace X := h.1
  exact Classical.choice L.exists_subcover

namespace Subcover

variable (C : L.Subcover)

/-- Keep the transition functions between the selected frames. -/
abbrev bundle : Bundle X (Fin C.d) where
  U j := L.U (C.index j)
  cover := C.cover
  affine j := L.affine (C.index j)
  g j k := L.g (C.index j) (C.index k)
  change j k l := L.change (C.index j) (C.index k) (C.index l)

/-- Forget the other local representatives of a section. -/
@[expose] def restrict (s : L.Section m) : C.bundle.Section m where
  val j := s.val (C.index j)
  agree j k := s.agree (C.index j) (C.index k)

theorem locus_restrict (s : L.Section m) : (C.restrict s).locus = s.locus := by
  apply C.bundle.opens_ext
  intro j
  rw [inf_comm, (C.restrict s).inf_locus, inf_comm s.locus]
  exact (s.inf_locus (C.index j)).symm

/-- Ampleness descends to the finite list of frames. -/
theorem ample (h : L.Ample) : C.bundle.Ample := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨m, hm, s, hx, ha⟩ := h.2 x
  exact ⟨m, hm, C.restrict s, by rw [C.locus_restrict]; exact hx,
    by rw [C.locus_restrict]; exact ha⟩

variable (t : C.bundle.Section m)

/-- In an arbitrary old frame glue the selected local functions after
multiplication by the transition to that frame. -/
theorem exists_extend_val (i : ι) :
    ∃ z : Γ(X, L.U i), ∀ j,
      res (show L.U i ⊓ L.U (C.index j) ≤ L.U i from inf_le_left) z =
        (L.g i (C.index j)).val ^ m * res inf_le_right (t.val j) := by
  let U := fun j => L.U i ⊓ L.U (C.index j)
  let a (j : Fin C.d) : Γ(X, U j) :=
    (L.g i (C.index j)).val ^ m * res inf_le_right (t.val j)
  have hc : TopCat.Presheaf.IsCompatible X.presheaf U a := by
    intro j k
    let W := U j ⊓ U k
    have hi : W ≤ L.U i := inf_le_left.trans inf_le_left
    have hj : W ≤ L.U (C.index j) := inf_le_left.trans inf_le_right
    have hk : W ≤ L.U (C.index k) := inf_le_right.trans inf_le_right
    change res (show W ≤ U j from inf_le_left) (a j) = res inf_le_right (a k)
    have h : res hj (t.val j) =
        res (le_inf hj hk) (L.g (C.index j) (C.index k)).val ^ m * res hk (t.val k) :=
      t.agree j k W hj hk
    simp only [a, map_mul, map_pow, res_res]
    rw [h, ← mul_assoc, ← mul_pow, L.change i (C.index j) (C.index k) W hi hj hk]
  have hcov : L.U i ≤ ⨆ j, U j := by
    unfold U
    rw [← inf_iSup_eq, C.cover, inf_top_eq]
  obtain ⟨z, hz, _⟩ := X.sheaf.existsUnique_gluing' U (L.U i)
    (fun _ => homOfLE inf_le_left) hcov a hc
  exact ⟨z, hz⟩

@[expose] def extendVal (i : ι) : Γ(X, L.U i) := (C.exists_extend_val t i).choose

private theorem extendVal_res (i : ι) (j : Fin C.d) (W : X.Opens) (hi : W ≤ L.U i)
    (hj : W ≤ L.U (C.index j)) :
    res hi (C.extendVal t i) =
      res (le_inf hi hj) (L.g i (C.index j)).val ^ m * res hj (t.val j) := by
  simpa only [extendVal, map_mul, map_pow, res_res] using
    congrArg (res (le_inf hi hj)) ((C.exists_extend_val t i).choose_spec j)

/-- Extend a section on the subcover to the original trivializations. -/
@[expose] def extend : L.Section m where
  val := C.extendVal t
  agree i l W hi hl := by
    apply C.bundle.eq_of_res
    intro j
    let V := W ⊓ C.bundle.U j
    have hi' : V ≤ L.U i := inf_le_left.trans hi
    have hl' : V ≤ L.U l := inf_le_left.trans hl
    have hj : V ≤ L.U (C.index j) := inf_le_right
    simp only [map_mul, map_pow, res_res]
    rw [C.extendVal_res t i j V hi' hj, C.extendVal_res t l j V hl' hj,
      ← mul_assoc, ← mul_pow, L.change i l (C.index j) V hi' hl' hj]

private theorem section_ext {κ : Type} {B : Bundle X κ} (s u : B.Section m)
    (h : ∀ i, s.val i = u.val i) : s = u := by
  cases s
  cases u
  congr 1
  exact funext h

@[simp] theorem restrict_extend : C.restrict (C.extend t) = t := by
  apply section_ext
  intro j
  apply C.bundle.eq_of_res
  intro k
  exact (C.extendVal_res t (C.index j) k _ inf_le_left inf_le_right).trans
    (t.agree j k _ inf_le_left inf_le_right).symm

@[simp] theorem extend_restrict (s : L.Section m) : C.extend (C.restrict s) = s := by
  apply section_ext
  intro i
  apply C.bundle.eq_of_res
  intro j
  exact (C.extendVal_res (C.restrict s) i j _ inf_le_left inf_le_right).trans
    (s.agree i (C.index j) _ inf_le_left inf_le_right).symm

@[expose] def sectionEquiv (m : ℕ) : L.Section m ≃ C.bundle.Section m where
  toFun := C.restrict
  invFun := C.extend
  left_inv := C.extend_restrict
  right_inv := C.restrict_extend

@[simp] theorem extend_val (j : Fin C.d) : (C.extend t).val (C.index j) = t.val j :=
  congrArg (fun v : C.bundle.Section m => v.val j) (C.restrict_extend t)

theorem locus_extend : (C.extend t).locus = t.locus := by
  rw [← C.locus_restrict (C.extend t), C.restrict_extend]

/-- The ratios on the original open are literally restrictions along
the equality of the two nonvanishing loci. -/
theorem ratio_extend (u : C.bundle.Section m) :
    (C.extend t).ratio (C.extend u) = res (C.locus_extend t).le (t.ratio u) := by
  apply C.bundle.eq_of_res
  intro j
  let W := (C.extend t).locus ⊓ C.bundle.U j
  have hj : W ≤ L.U (C.index j) := inf_le_right
  have hs : W ≤ (C.extend t).locus := inf_le_left
  apply ((C.extend t).isUnit_restrict _ hj hs).mul_right_inj.mp
  rw [(C.extend t).mul_ratio (C.extend u) _ hj hs, C.extend_val, C.extend_val, res_res]
  exact (t.mul_ratio u j hj (hs.trans (C.locus_extend t).le)).symm

theorem ratio_restrict (s u : L.Section m) :
    (C.restrict s).ratio (C.restrict u) = res (C.locus_restrict s).le (s.ratio u) := by
  apply C.bundle.eq_of_res
  intro j
  let W := (C.restrict s).locus ⊓ C.bundle.U j
  have hj : W ≤ C.bundle.U j := inf_le_right
  have hs : W ≤ (C.restrict s).locus := inf_le_left
  apply ((C.restrict s).isUnit_restrict _ hj hs).mul_right_inj.mp
  rw [(C.restrict s).mul_ratio (C.restrict u) _ hj hs, res_res]
  exact (s.mul_ratio u (C.index j) hj (hs.trans (C.locus_restrict s).le)).symm

theorem ample_iff : C.bundle.Ample ↔ L.Ample := by
  refine ⟨fun h => ⟨h.1, fun x => ?_⟩, C.ample⟩
  obtain ⟨m, hm, s, hx, ha⟩ := h.2 x
  exact ⟨m, hm, C.extend s, by rw [C.locus_extend]; exact hx,
    by rw [C.locus_extend]; exact ha⟩

end Subcover
end UniformSkoda.Polarization.Bundle
