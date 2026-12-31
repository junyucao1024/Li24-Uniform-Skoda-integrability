module

public import UniformSkoda.Polarization.SheafPowerTensor
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic

/-!
# Local frames of the powers of an invertible sheaf

Use the powers of Axiom Stacks (Tag 01CU) with their unit and successor
isomorphisms. This construction depends only on a frame over an open.
On an arbitrary overlap, its change of frame is the corresponding
power of the original change of frame.
-/

public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open Stacks.SheafDescent Stacks.SheafOfModules.Tensor Stacks.Ample

namespace UniformSkoda.Polarization.Sheaf

variable {X : Scheme.{0}} {U V W : X.Opens} {L M : X.Modules}

/-- Evaluate a module isomorphism on the rings used by Axiom Stacks frames. -/
def frameEquiv (e : L ≅ M) (W : X.Opens) :
    L.val.obj (op W) ≃ₗ[(Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf
      X.presheaf).obj (op W)] M.val.obj (op W) :=
  ((SheafOfModules.evaluation _ (op W)).mapIso e).toLinearEquiv

/-- Transport a frame by an isomorphism of sheaves of modules. -/
def pullFrame (e : L ≅ M) (T : Trivialization X.presheaf M.val U) :
    Trivialization X.presheaf L.val U where
  θ W h :=
    (frameEquiv e W).trans (T.θ W h)
  θ_naturality {_W W'} h k a :=
    (congrArg (T.θ W' (k ≫ h))
      (PresheafOfModules.naturality_apply e.hom.val k.op a)).trans
        (T.θ_naturality h k _)

/-- Using the same isomorphism for both frames preserves their transition. -/
theorem pullFrame_transition (e : L ≅ M)
    (T : Trivialization X.presheaf M.val U) (T' : Trivialization X.presheaf M.val V)
    (h : W ⟶ U) (k : W ⟶ V) :
    (pullFrame e T).θ W h ((pullFrame e T').basisAt k) = T.θ W h (T'.basisAt k) := by
  have hb : e.hom.val.app (op W) ((pullFrame e T').basisAt k) = T'.basisAt k :=
    (T'.θ W k).injective (((pullFrame e T').θ_basisAt k).trans (T'.θ_basisAt k).symm)
  exact congrArg (T.θ W h) hb

/-- Canonical frame of the structure sheaf. -/
def unitFrame (U : X.Opens) : Trivialization X.presheaf (unitModule X).val U where
  θ _ _ := LinearEquiv.refl _ _
  θ_naturality _ _ _ := rfl

theorem unitFrame_transition (h : W ⟶ U) (k : W ⟶ V) :
    (unitFrame U).θ W h ((unitFrame V).basisAt k) = 1 :=
  (unitFrame V).θ_basisAt k

variable [IsInvertibleModule X L]

/-- Read the successor isomorphism at the sheaf tensor product. -/
def powerSuccIso (L : X.Modules) [IsInvertibleModule X L] (n : ℕ) :
    tensorPowModule X L ((n + 1 : ℕ) : ℤ) ≅
      ((sheafTensor X.sheaf).obj (tensorPowModule X L (n : ℤ))).obj L :=
  AlgebraicGeometry.SheafOfModules.tensorPowSuccIso X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L n ≪≫
    AlgebraicGeometry.SheafOfModules.tensorIso X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) (tensorPowModule X L n) L

/-- The frame of the actual tensor power induced by a local frame of `L`. -/
def power (T : Trivialization X.presheaf L.val U) :
    (n : ℕ) → Trivialization X.presheaf (tensorPowModule X L (n : ℤ)).val U
  | 0 => pullFrame (tensorPowModuleZeroIso X L) (unitFrame U)
  | n + 1 => pullFrame (powerSuccIso L n) (tensorFrame (power T n) T)

/-- Transition functions of the `n`-th tensor power are the `n`-th powers
of the transition functions of `L`. -/
theorem power_transition
    (T : Trivialization X.presheaf L.val U) (T' : Trivialization X.presheaf L.val V)
    (n : ℕ) (h : W ⟶ U) (k : W ⟶ V) :
    (power T n).θ W h ((power T' n).basisAt k) = (T.θ W h (T'.basisAt k)) ^ n := by
  induction n with
  | zero =>
    exact (pullFrame_transition (tensorPowModuleZeroIso X L) (unitFrame U) (unitFrame V) h k).trans
      ((unitFrame_transition h k).trans (pow_zero _).symm)
  | succ n ih =>
    refine (pullFrame_transition (powerSuccIso L n)
      (tensorFrame (power T n) T) (tensorFrame (power T' n) T') h k).trans ?_
    refine (tensorFrame_transition (power T n) (power T' n) T T' h k).trans ?_
    exact (congrArg (· * T.θ W h (T'.basisAt k)) ih).trans (pow_succ _ n).symm

end UniformSkoda.Polarization.Sheaf
