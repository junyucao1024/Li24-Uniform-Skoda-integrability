module

public import UniformSkoda.Polarization.SheafPowerDescent

/-!
# Tensor products of local frames

The two sectionwise linear equivalences give the tensor coordinates
before sheafification. The construction in `SheafPowerDescent` carries
them to the Axiom Stacks sheaf tensor, on arbitrary open subsets.
-/

public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open Stacks.SheafDescent Stacks.SheafOfModules.Tensor
open scoped TensorProduct

namespace UniformSkoda.Polarization.Sheaf

variable {X : Scheme.{0}} {U V W : X.Opens} {L M : X.Modules}

/-- The frame read over the commutative ring of functions. -/
def coordinates (T : Trivialization X.presheaf L.val U) (h : W ⟶ U) :
    Γ(L, W) ≃ₗ[Γ(X, W)] Γ(X, W) :=
  T.θ W h

/-- Coordinates on the presheaf of sectionwise tensor products. -/
def tensorCoordinates (T : Trivialization X.presheaf L.val U)
    (S : Trivialization X.presheaf M.val U) (h : W ⟶ U) :
    Γ(L, W) ⊗[Γ(X, W)] Γ(M, W) ≃ₗ[Γ(X, W)] Γ(X, W) :=
  (TensorProduct.congr (coordinates T h) (coordinates S h)).trans
    (TensorProduct.lid Γ(X, W) Γ(X, W))

theorem tensorCoordinates_tmul (T : Trivialization X.presheaf L.val U)
    (S : Trivialization X.presheaf M.val U) (h : W ⟶ U) (m : Γ(L, W)) (n : Γ(M, W)) :
    tensorCoordinates T S h (m ⊗ₜ[Γ(X, W)] n) = T.θ W h m * S.θ W h n := by
  unfold tensorCoordinates
  rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul]
  rfl

/-- The tensor coordinates commute with all restrictions. -/
def presheafTensorFrame (T : Trivialization X.presheaf L.val U)
    (S : Trivialization X.presheaf M.val U) :
    Trivialization X.presheaf (PresheafOfModules.tensorObj (O := X.presheaf) L.val M.val) U where
  θ _ h := tensorCoordinates T S h
  θ_naturality {W W'} h k m := by
    let P := PresheafOfModules.tensorObj (O := X.presheaf) L.val M.val
    let f : Γ(L, W) ⊗[Γ(X, W)] Γ(M, W) →+ Γ(L, W') ⊗[Γ(X, W')] Γ(M, W') :=
      (P.map k.op).hom.toAddMonoidHom
    change Γ(L, W) ⊗[Γ(X, W)] Γ(M, W) at m
    change tensorCoordinates T S (k ≫ h) (f m) =
      X.presheaf.map k.op (tensorCoordinates T S h m)
    induction m using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      have hr : f (a ⊗ₜ[Γ(X, W)] b) =
          (L.val.map k.op a) ⊗ₜ[Γ(X, W')] (M.val.map k.op b) :=
        ModuleCat.tensorRestrictMap_tmul (X.presheaf.map k.op).hom
          (L.val.restrictₛₗ k.op) (M.val.restrictₛₗ k.op) a b
      rw [hr, tensorCoordinates_tmul T S h a b]
      refine (tensorCoordinates_tmul T S (k ≫ h) (L.val.map k.op a) (M.val.map k.op b)).trans ?_
      exact (congrArg₂ (· * ·) (T.θ_naturality h k a) (S.θ_naturality h k b)).trans
        (map_mul (X.presheaf.map k.op).hom _ _).symm


theorem presheafTensorFrame_transition
    (T : Trivialization X.presheaf L.val U) (T' : Trivialization X.presheaf L.val V)
    (S : Trivialization X.presheaf M.val U) (S' : Trivialization X.presheaf M.val V)
    (h : W ⟶ U) (k : W ⟶ V) :
    (presheafTensorFrame T S).θ W h ((presheafTensorFrame T' S').basisAt k) =
      T.θ W h (T'.basisAt k) * S.θ W h (S'.basisAt k) := by
  let b := T'.basisAt k ⊗ₜ[Γ(X, W)] S'.basisAt k
  have hb : (presheafTensorFrame T' S').basisAt k = b := by
    apply ((presheafTensorFrame T' S').θ W k).injective
    refine ((presheafTensorFrame T' S').θ_basisAt k).trans (Eq.symm ?_)
    refine (tensorCoordinates_tmul T' S' k (T'.basisAt k) (S'.basisAt k)).trans ?_
    exact (congrArg₂ (· * ·) (T'.θ_basisAt k) (S'.θ_basisAt k)).trans (one_mul _)
  exact (congrArg ((presheafTensorFrame T S).θ W h) hb).trans
    (tensorCoordinates_tmul T S h _ _)

/-- Tensoring frames of two modules gives a frame of the sheaf tensor. -/
def tensorFrame (T : Trivialization X.presheaf L.val U)
    (S : Trivialization X.presheaf M.val U) :
    Trivialization X.presheaf (((sheafTensor X.sheaf).obj L).obj M).val U :=
  sheafifyFrame (presheafTensorFrame T S)

/-- Transition functions multiply under the sheaf tensor product. -/
theorem tensorFrame_transition
    (T : Trivialization X.presheaf L.val U) (T' : Trivialization X.presheaf L.val V)
    (S : Trivialization X.presheaf M.val U) (S' : Trivialization X.presheaf M.val V)
    (h : W ⟶ U) (k : W ⟶ V) :
    (tensorFrame T S).θ W h ((tensorFrame T' S').basisAt k) =
      T.θ W h (T'.basisAt k) * S.θ W h (S'.basisAt k) :=
  (sheafifyFrame_transition (presheafTensorFrame T S) (presheafTensorFrame T' S') h k).trans
    (presheafTensorFrame_transition T T' S S' h k)

end UniformSkoda.Polarization.Sheaf
