module

public import UniformSkoda.Polarization.SheafChart
public import UniformSkoda.Polarization.Ratio

/-!
# Global sections as compatible local coordinates

A family of frames of a module with the transition functions of the
`n`-th tensor power identifies its global sections with sections written
in the affine charts of the bundle. The inverse uses gluing of sections
of the original sheaf of modules.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Ample Stacks.NonvanishingOpen

namespace UniformSkoda.Polarization.Sheaf

variable {X : Scheme.{0}} {M : X.Modules} {U W : X.Opens}

/-- Coordinates of the restriction of a global section to a smaller open. -/
theorem res_trivTop (t : Triv M U) (h : W ≤ U) (s : Γ(M, ⊤)) :
    res h (trivTop t s) =
      triv t (homOfLE h) (M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s) := by
  change X.presheaf.map (homOfLE h).op (triv t (𝟙 U) _) = _
  rw [← triv_res t (𝟙 U) (homOfLE h) (homOfLE h)]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

variable {ι : Type} (B : Bundle X ι) (n : ℕ) (M : X.Modules) (T : ∀ i, Triv M (B.U i))

/-- Transition functions in the frames of `M` give exactly the changes
of coordinates prescribed by the `n`-th power of the bundle. -/
@[expose] def Compatible : Prop :=
  ∀ i j (W : X.Opens) (hi : W ≤ B.U i) (hj : W ≤ B.U j),
    transition (T i) (T j) hi hj = res (le_inf hi hj) (B.g i j).val ^ n

variable {B n M T} (hT : Compatible B n M T)

/-- Read a global section in the chosen frames. -/
@[expose] def Compatible.toSection (s : Γ(M, ⊤)) : B.Section n where
  val i := trivTop (T i) s
  agree i j W hi hj := by
    rw [res_trivTop, res_trivTop, change_coordinates (T i) (T j) hi hj, hT i j W hi hj]

theorem Compatible.toSection_injective : Function.Injective hT.toSection := by
  intro s u he
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩ B.U ⊤
    (fun _ => homOfLE le_top) B.cover.ge s u ?_
  intro i
  exact ((T i).θ _ (𝟙 _)).injective (congrArg (fun z : B.Section n => z.val i) he)

private theorem section_ext {s u : B.Section n} (h : ∀ i, s.val i = u.val i) : s = u := by
  cases s
  cases u
  congr 1
  exact funext h

include hT in
/-- The local sections specified by the coordinates agree as actual
sections on overlaps. -/
theorem Compatible.isCompatible (s : B.Section n) (a : ∀ i, Γ(M, B.U i))
    (ha : ∀ i, triv (T i) (𝟙 _) (a i) = s.val i) :
    TopCat.Presheaf.IsCompatible M.presheaf B.U a := by
  intro i j
  let W := B.U i ⊓ B.U j
  have hi : W ≤ B.U i := inf_le_left
  have hj : W ≤ B.U j := inf_le_right
  apply ((T i).θ W (homOfLE hi)).injective
  change triv (T i) (homOfLE hi) (M.presheaf.map (homOfLE hi).op (a i)) =
    triv (T i) (homOfLE hi) (M.presheaf.map (homOfLE hj).op (a j))
  rw [change_coordinates (T i) (T j) hi hj (M.presheaf.map (homOfLE hj).op (a j)),
    hT i j W hi hj, triv_res (T i) (𝟙 _) (homOfLE hi) (homOfLE hi),
    triv_res (T j) (𝟙 _) (homOfLE hj) (homOfLE hj), ha, ha]
  exact s.agree i j W hi hj

theorem Compatible.toSection_surjective : Function.Surjective hT.toSection := by
  intro s
  let a (i : ι) : Γ(M, B.U i) := ((T i).θ _ (𝟙 _)).symm (s.val i)
  have ha (i : ι) : triv (T i) (𝟙 _) (a i) = s.val i :=
    ((T i).θ _ (𝟙 _)).apply_symm_apply _
  obtain ⟨u, hu, _⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩ B.U ⊤
    (fun _ => homOfLE le_top) B.cover.ge a (hT.isCompatible s a ha)
  refine ⟨u, section_ext fun i => ?_⟩
  exact (congrArg (triv (T i) (𝟙 _)) (hu i)).trans (ha i)

/-- The coordinates are in bijection with the sections of the sheaf. -/
@[expose] def Compatible.equiv : Γ(M, ⊤) ≃ B.Section n :=
  Equiv.ofBijective hT.toSection ⟨hT.toSection_injective, hT.toSection_surjective⟩

theorem Compatible.equiv_val (s : Γ(M, ⊤)) (i : ι) :
    (hT.equiv s).val i = trivTop (T i) s := rfl

/-- The coordinate description preserves the open defined by generation
of the stalk, using the local nonvanishing theorem from Axiom Stacks. -/
theorem Compatible.equiv_locus [IsInvertibleModule X M] (s : Γ(M, ⊤)) :
    (hT.equiv s).locus = nonvanishingOpen X M s := by
  apply B.opens_ext
  intro i
  rw [inf_comm, Bundle.Section.inf_locus, hT.equiv_val]
  exact Opens.ext (nonvanishingLocus_inter (T i) s).symm

end UniformSkoda.Polarization.Sheaf
