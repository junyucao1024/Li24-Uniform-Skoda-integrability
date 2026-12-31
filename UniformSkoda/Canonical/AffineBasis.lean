module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Trivializations on the affine basis

We use the extension and isomorphism tests on a basis in Mathlib.
A compatible section on the affine opens defines a unique homomorphism
from the structure sheaf. If multiplication by the section is bijective
there, the homomorphism is an isomorphism on the whole scheme.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace UniformSkoda.Canonical

variable {X : Scheme.{0}} {M : X.Modules}

/-- The structure sheaf as a module over itself. -/
abbrev structureModule (X : Scheme.{0}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem affine_basis :
    Opens.IsBasis (Set.range (fun U : X.affineOpens => U.val)) := by
  rw [Subtype.range_val]
  exact X.isBasis_affineOpens

private abbrev underlying (M : X.Modules) : TopCat.Sheaf (Type 0) X :=
  (sheafCompose _ (forget Ab)).obj ⟨M.presheaf, M.isSheaf⟩

private abbrev points (X : Scheme.{0}) : TopCat.Presheaf (Type 0) X :=
  (Functor.const _).obj PUnit

/-- Extension of a section on the affine basis to a global homomorphism. -/
theorem exists_hom (s : ∀ U : X.affineOpens, Γ(M, U.val))
    (hs : ∀ {U V : X.affineOpens} (h : V ≤ U),
      M.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op (s U) = s V) :
    ∃ f : structureModule X ⟶ M, ∀ U : X.affineOpens, f.app U.val (1 : Γ(X,U.val)) = s U := by
  let B := fun U : X.affineOpens => U.val
  let α : (inducedFunctor B).op ⋙ points X ⟶ (inducedFunctor B).op ⋙ (underlying M).obj :=
    { app := fun U => ↾(fun _ => s U.unop)
      naturality := by
        intro U V i
        ext u
        exact (hs i.unop.hom.le).symm }
  let β := TopCat.Sheaf.restrictHomEquivHom (points X) (underlying M) affine_basis α
  let t : M.sections := ((underlying M).obj.sectionsEquivHom PUnit).symm β
  refine ⟨M.unitHomEquiv.symm t, fun U => ?_⟩
  change (M.unitHomEquiv (M.unitHomEquiv.symm t)).val (op U.val) = s U
  rw [Equiv.apply_symm_apply]
  change β.app (op U.val) PUnit.unit = _
  rw [show β.app (op U.val) = α.app (op U) from
    TopCat.Sheaf.extend_hom_app _ _ affine_basis α U]
  rfl

/-- It is enough to test bijectivity of a map on the affine opens. -/
theorem isIso_of_affine {N : X.Modules} (f : M ⟶ N)
    (h : ∀ U : X.affineOpens, Function.Bijective (f.app U.val)) : IsIso f := by
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  let G : TopCat.Sheaf Ab X := ⟨N.presheaf, N.isSheaf⟩
  let g : F ⟶ G := ⟨f.mapPresheaf⟩
  have : IsIso g := TopCat.Sheaf.isIso_iff_isIso_basis affine_basis
    (fun U => (ConcreteCategory.isIso_iff_bijective _).mpr (h U))
  have : IsIso ((Scheme.Modules.toPresheaf X).map f) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ Ab).map g))
  exact isIso_of_reflects_iso f (Scheme.Modules.toPresheaf X)

/-- A morphism out of the structure sheaf acts by multiplication by
the image of `1`. -/
theorem hom_apply (f : structureModule X ⟶ M) (U : X.Opens) (a : Γ(X, U)) :
    f.app U a = a • f.app U (1 : Γ(X, U)) := by
  exact (congrArg (fun r : Γ(X, U) => f.app U r) (mul_one a).symm).trans
    (Scheme.Modules.Hom.app_smul f a (1 : Γ(X, U)))

/-- A basis given on all affine opens trivializes the sheaf. -/
theorem exists_iso (s : ∀ U : X.affineOpens, Γ(M, U.val))
    (hs : ∀ {U V : X.affineOpens} (h : V ≤ U),
      M.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op (s U) = s V)
    (hb : ∀ U, Function.Bijective (fun a : Γ(X, U.val) => a • s U)) :
    ∃ f : structureModule X ≅ M, ∀ U : X.affineOpens, f.hom.app U.val (1 : Γ(X,U.val)) = s U := by
  obtain ⟨f, hf⟩ := exists_hom s hs
  have : IsIso f := by
    apply isIso_of_affine
    intro U
    change Function.Bijective (fun a : Γ(X,U.val) => f.app U.val a)
    have he : (fun a : Γ(X,U.val) => f.app U.val a) = fun a : Γ(X,U.val) => a • s U :=
      funext fun a => (hom_apply f U.val a).trans (congrArg (a • ·) (hf U))
    rw [he]
    exact hb U
  exact ⟨asIso f, hf⟩

/-- The value at 1 is a basis on every open. -/
theorem iso_bijective (f : structureModule X ≅ M) (U : X.Opens) :
    Function.Bijective (fun a : Γ(X,U) => a • f.hom.app U (1 : Γ(X,U))) := by
  have he : (fun a : Γ(X,U) => f.hom.app U a) =
      fun a : Γ(X,U) => a • f.hom.app U (1 : Γ(X,U)) := funext (hom_apply f.hom U)
  rw [← he]
  exact ConcreteCategory.bijective_of_isIso (f.hom.app U)

/-- The generators defined by a single morphism restrict to one another. -/
theorem hom_res (f : structureModule X ⟶ M) {U V : X.Opens} (h : V ≤ U) :
    M.presheaf.map (homOfLE h).op (f.app U (1 : Γ(X,U))) = f.app V (1 : Γ(X,V)) := by
  have hnat := ConcreteCategory.congr_hom
    (f.mapPresheaf.naturality (homOfLE h).op) (1 : Γ(X,U))
  refine hnat.symm.trans ?_
  exact congrArg (fun a : Γ(X,V) => f.app V a) (map_one (X.presheaf.map (homOfLE h).op).hom)

/-- Maps out of the structure sheaf are determined by their affine generators. -/
theorem hom_ext {f g : structureModule X ⟶ M}
    (h : ∀ U : X.affineOpens, f.app U.val (1 : Γ(X,U.val)) = g.app U.val (1 : Γ(X,U.val))) :
    f = g := by
  apply (Scheme.Modules.toPresheaf X).map_injective
  apply TopCat.Sheaf.hom_ext _ ⟨_, M.isSheaf⟩ affine_basis
  intro U
  ext a
  exact (hom_apply f U.val a).trans
    ((congrArg ((show Γ(X,U.val) from a) • ·) (h U)).trans (hom_apply g U.val a).symm)

end UniformSkoda.Canonical
