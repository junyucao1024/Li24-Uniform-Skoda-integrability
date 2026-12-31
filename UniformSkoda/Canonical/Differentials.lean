module

public import UniformSkoda.Polarization.MorphismScalar
public import StacksFrontier.AlgebraicGeometry.AffineDifferentialsIso.Surjective
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison

/-!
# Relative differentials on complex affine charts

Axiom Stacks, Tag 01UT, compares the sheaf of relative differentials on
an affine open with differentials of its coordinate ring over the ring
of sections of an affine open in the base. For a scheme over `Spec ℂ`,
identify the latter ring with `ℂ`. The resulting linear equivalences carry
the universal differentials to one another and commute with restriction.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open UniformSkoda.ProjectiveScheme
open Stacks.AlgebraicGeometry

namespace UniformSkoda.Canonical

section Scalars

variable {A A' B : CommRingCat.{0}} {f : A ⟶ B} {f' : A' ⟶ B}

/-- The universal derivation relative to the target of `g` annihilates the
image of the original base. -/
private def rebaseDerivation (g : A ⟶ A') (h : g ≫ f' = f) :
    (CommRingCat.KaehlerDifferential f').Derivation f :=
  ModuleCat.Derivation.mk (CommRingCat.KaehlerDifferential.D f').d
    (CommRingCat.KaehlerDifferential.D f').d_add
    (CommRingCat.KaehlerDifferential.D f').d_mul
    fun a => by
      rw [← h]
      exact (CommRingCat.KaehlerDifferential.D f').d_map (g a)

private theorem rebase_d (g : A ⟶ A') (h : g ≫ f' = f) (a : B) :
    (rebaseDerivation g h).desc (CommRingCat.KaehlerDifferential.d a) =
      CommRingCat.KaehlerDifferential.d a :=
  (rebaseDerivation g h).desc_d a

/-- A change of the base by an isomorphism, keeping the same algebra,
identifies the modules of Kähler differentials. -/
def rebaseIso (e : A ≅ A') (h : e.hom ≫ f' = f) :
    CommRingCat.KaehlerDifferential f ≅ CommRingCat.KaehlerDifferential f' where
  hom := (rebaseDerivation e.hom h).desc
  inv := (rebaseDerivation e.inv (show e.inv ≫ f = f' by rw [← h, e.inv_hom_id_assoc])).desc
  hom_inv_id := by
    apply CommRingCat.KaehlerDifferential.ext
    intro a
    rw [ConcreteCategory.comp_apply, rebase_d, rebase_d]
    rfl
  inv_hom_id := by
    apply CommRingCat.KaehlerDifferential.ext
    intro a
    rw [ConcreteCategory.comp_apply, rebase_d, rebase_d]
    rfl

theorem rebaseIso_d (e : A ≅ A') (h : e.hom ≫ f' = f) (a : B) :
    (rebaseIso e h).hom (CommRingCat.KaehlerDifferential.d a) =
      CommRingCat.KaehlerDifferential.d a :=
  rebase_d e.hom h a

end Scalars

attribute [local instance] affineSectionAlgebra

variable {X : Scheme.{0}} (π : X ⟶ ground) (U : X.affineOpens)

/-- The structural algebra map on an affine chart comes from the
structure morphism by identifying the sections of the base with ℂ. -/
theorem affineScalars_eq :
    (Scheme.ΓSpecIso (.of ℂ)).inv ≫ π.appLE ⊤ U.val le_top = affineScalars π U :=
  CommRingCat.hom_ext (Polarization.scalar_of_affine π U)

/-- The ring-theoretic module over ℂ is the module of sections of the
sheaf of relative differentials on this affine chart. -/
def oneEquiv :
    Ω[AffineSections π U⁄ℂ] ≃ₗ[AffineSections π U] Γ(π.relativeDifferentials, U.val) :=
  have := AffineDifferentialsIso.isIso_kaehlerToSections π U.property
    (V := ⊤) le_top (isAffineOpen_top ground)
  ((rebaseIso (Scheme.ΓSpecIso (.of ℂ)).symm (affineScalars_eq π U)) ≪≫
    asIso (AffineDifferentials.kaehlerToSections π ⊤ U.val le_top)).toLinearEquiv

/-- Comparison on the generating differentials. -/
theorem oneEquiv_d (a : AffineSections π U) :
    oneEquiv π U (KaehlerDifferential.D ℂ (AffineSections π U) a) =
      π.universalRelativeDerivation.d (X := .op U.val) a := by
  have e := rebaseIso_d (Scheme.ΓSpecIso (.of ℂ)).symm (affineScalars_eq π U) a
  exact (congrArg (AffineDifferentials.kaehlerToSections π ⊤ U.val le_top).hom e).trans
    (AffineDifferentials.kaehlerToSections_d π ⊤ U.val le_top a)

variable {U} {V : X.affineOpens}

/-- Restriction of exact differentials. -/
theorem oneEquiv_res_d (h : V ≤ U) (a : AffineSections π U) :
    π.relativeDifferentials.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op
        (oneEquiv π U (KaehlerDifferential.D ℂ (AffineSections π U) a)) =
      oneEquiv π V (KaehlerDifferential.D ℂ (AffineSections π V) (affineRestriction π h a)) := by
  rw [oneEquiv_d, oneEquiv_d]
  exact (π.universalRelativeDerivation.d_map (homOfLE (show V.val ≤ U.val from h)).op a).symm

/-- Naturality for every one-form. The algebra on the smaller chart
is that of the restriction homomorphism used in `UniformSkoda.pullForm`. -/
theorem oneEquiv_res (h : V ≤ U) (ω : Ω[AffineSections π U⁄ℂ]) :
    letI := (affineRestriction π h).toAlgebra
    haveI : IsScalarTower ℂ (AffineSections π U) (AffineSections π V) :=
      IsScalarTower.of_algebraMap_eq' (affineRestriction π h).comp_algebraMap.symm
    π.relativeDifferentials.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op
        (oneEquiv π U ω) =
      oneEquiv π V (KaehlerDifferential.map ℂ ℂ (AffineSections π U) (AffineSections π V) ω) := by
  let := (affineRestriction π h).toAlgebra
  have : IsScalarTower ℂ (AffineSections π U) (AffineSections π V) :=
    IsScalarTower.of_algebraMap_eq' (affineRestriction π h).comp_algebraMap.symm
  have hω : ω ∈ Submodule.span (AffineSections π U)
      (Set.range (KaehlerDifferential.D ℂ (AffineSections π U))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [KaehlerDifferential.map_D]
    exact oneEquiv_res_d π h a
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul a x _ hx =>
    rw [map_smul, Scheme.Modules.map_smul, hx, map_smul]
    exact (map_smul (oneEquiv π V) (affineRestriction π h a) _).symm

/-- The exterior-power comparison can use quasi-coherence with no
hypothesis on the structural morphism. -/
theorem oneQuasicoherent : π.relativeDifferentials.IsQuasicoherent :=
  π.isQuasicoherent_relativeDifferentials

end UniformSkoda.Canonical
