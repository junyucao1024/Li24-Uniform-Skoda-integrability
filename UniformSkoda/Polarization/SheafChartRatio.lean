module

public import UniformSkoda.Polarization.SheafChartSections

/-!
# Ratios of global sections and normalized projective coordinates

On every open where a section generates the invertible sheaf, the ratio
computed by the affine bundle charts is the unique function whose product
with the denominator is the numerator, as an equality of sheaf sections.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Ample Stacks.NonvanishingOpen

namespace UniformSkoda.Polarization.Sheaf

variable {X : Scheme.{0}} (M : X.Modules)

/-- Restriction from global sections to the indicated open. -/
@[expose] def resGlobal (W : X.Opens) (s : Γ(M, ⊤)) : Γ(M, W) :=
  M.presheaf.map (homOfLE le_top).op s

theorem map_resGlobal {V W : X.Opens} (h : V ≤ W) (s : Γ(M, ⊤)) :
    M.presheaf.map (homOfLE h).op (resGlobal M W s) = resGlobal M V s := by
  unfold resGlobal
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

variable {ι : Type} {B : Bundle X ι} {n : ℕ} {M} {T : ∀ i, Triv M (B.U i)}
  (hT : Compatible B n M T) {W : X.Opens}

theorem Compatible.triv_resGlobal (i : ι) (hi : W ≤ B.U i) (s : Γ(M, ⊤)) :
    triv (T i) (homOfLE hi) (resGlobal M W s) = res hi ((hT.equiv s).val i) :=
  (res_trivTop (T i) hi s).symm

/-- Local expression of multiplication by a function in coordinates. -/
theorem Compatible.smul_resGlobal_iff (s t : Γ(M, ⊤)) (f : Γ(X, W)) :
    f • resGlobal M W s = resGlobal M W t ↔ ∀ i,
      res (show W ⊓ B.U i ≤ B.U i from inf_le_right) ((hT.equiv s).val i) *
        res inf_le_left f = res inf_le_right ((hT.equiv t).val i) := by
  have hloc (i : ι) :
      M.presheaf.map (homOfLE (show W ⊓ B.U i ≤ W from inf_le_left)).op (f • resGlobal M W s) =
        M.presheaf.map (homOfLE inf_le_left).op (resGlobal M W t) ↔
      res (show W ⊓ B.U i ≤ B.U i from inf_le_right) ((hT.equiv s).val i) *
        res inf_le_left f = res inf_le_right ((hT.equiv t).val i) := by
    rw [M.map_smul, map_resGlobal, map_resGlobal]
    have hi : W ⊓ B.U i ≤ B.U i := inf_le_right
    refine Iff.trans ((T i).θ _ (homOfLE hi)).injective.eq_iff.symm ?_
    change triv (T i) (homOfLE hi) (res inf_le_left f • resGlobal M (W ⊓ B.U i) s) =
      triv (T i) (homOfLE hi) (resGlobal M (W ⊓ B.U i) t) ↔ _
    rw [triv_smul, hT.triv_resGlobal, hT.triv_resGlobal, mul_comm]
  constructor
  · intro h i
    exact (hloc i).mp (by rw [h])
  · intro h
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩ (fun i => W ⊓ B.U i) W
      (fun _ => homOfLE inf_le_left) ?_ _ _ (fun i => (hloc i).mpr (h i))
    rw [← inf_iSup_eq, B.cover, inf_top_eq]

/-- The coordinate ratio is characterized intrinsically by the two
sections in the sheaf, on every subopen of the generating locus. -/
theorem Compatible.ratio_eq_iff (s t : Γ(M, ⊤)) (h : W ≤ (hT.equiv s).locus)
    (f : Γ(X, W)) :
    res h ((hT.equiv s).ratio (hT.equiv t)) = f ↔ f • resGlobal M W s = resGlobal M W t := by
  rw [hT.smul_resGlobal_iff]
  constructor
  · rintro rfl i
    rw [res_res]
    exact (hT.equiv s).mul_ratio (hT.equiv t) i _ _
  · intro hf
    apply B.eq_of_res
    intro i
    have hi : W ⊓ B.U i ≤ B.U i := inf_le_right
    have hs : W ⊓ B.U i ≤ (hT.equiv s).locus := inf_le_left.trans h
    apply ((hT.equiv s).isUnit_restrict i hi hs).mul_right_inj.mp
    rw [res_res, (hT.equiv s).mul_ratio (hT.equiv t) i hi hs]
    exact (hf i).symm

variable (L : X.Modules) [IsInvertibleModule X L]

/-- In degree one the very same sheaf `L` supplies the frames. -/
theorem originalCompatible : Compatible (bundle L) 1 L (chart L) := by
  intro i j W hi hj
  rw [pow_one, bundle_transition L i j hi hj]
  rfl

/-- Coordinates of the sections of `L` itself. -/
@[expose] def originalEquiv : Γ(L, ⊤) ≃ (bundle L).Section 1 := (originalCompatible L).equiv

theorem originalEquiv_locus (s : Γ(L, ⊤)) :
    (originalEquiv L s).locus = nonvanishingOpen X L s :=
  (originalCompatible L).equiv_locus s

end UniformSkoda.Polarization.Sheaf
