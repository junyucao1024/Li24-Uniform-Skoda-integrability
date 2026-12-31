module

public import UniformSkoda.Polarization.Sheaf
public import UniformSkoda.Polarization

/-!
# Projective embeddings by sections of an invertible sheaf

The coordinates are sections of the actual tensor power of the module.
On the inverse image of a standard open, the pullback of each normalized
coordinate multiplies the denominator section into the numerator.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open Stacks.Ample Stacks.AmpleTheory
open UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Polarization.Sheaf

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{0}} (L : X.Modules) [IsInvertibleModule X L]

/-- A linear system inducing an immersion over `Spec ℂ`. -/
structure Embedding (σ : X ⟶ ground) (m : ℕ) where
  d : ℕ
  sections : Fin d → Γ(tensorPowModule X L (m : ℤ), ⊤)
  map : X ⟶ Space ℂ d
  immersion : IsImmersion map
  projection_eq : map ≫ projection ℂ d = σ
  nonvanishing : ∀ i, map ⁻¹ᵁ standard ℂ i = powNonvanishingOpen X L m (sections i)
  coordinates : ∀ i j, map.app (standard ℂ i) (sectionMap ℂ i (MvPolynomial.X j)) •
      resGlobal _ (map ⁻¹ᵁ standard ℂ i) (sections i) =
      resGlobal _ (map ⁻¹ᵁ standard ℂ i) (sections j)

attribute [instance] Embedding.immersion

variable {σ : X ⟶ ground} {m : ℕ}

theorem ratio_eq_iff (u v : (bundle L).Section m) {W : X.Opens} (h : W ≤ u.locus)
    (f : Γ(X, W)) :
    res h (u.ratio v) = f ↔
    f • resGlobal _ W ((sectionEquiv L m).symm u) =
        resGlobal _ W ((sectionEquiv L m).symm v) := by
  obtain ⟨s, rfl⟩ := (sectionEquiv L m).surjective u
  obtain ⟨t, rfl⟩ := (sectionEquiv L m).surjective v
  simp only [Equiv.symm_apply_apply]
  exact sectionEquiv_ratio_eq_iff L m s t h f

/-- Recover the global sections of the tensor power from the affine
expressions used in the construction of the immersion. -/
@[expose] def ofBundle (e : (bundle L).Embedding σ m) : Embedding L σ m where
  d := e.d
  sections i := (sectionEquiv L m).symm (e.sections i)
  map := e.map
  immersion := e.immersion
  projection_eq := e.projection_eq
  nonvanishing i := by
    rw [sectionEquiv_symm_locus]
    exact Bundle.projectiveMap_preimage _ _ _ _
  coordinates i j := by
    have he : e.map ⁻¹ᵁ standard ℂ i = (e.sections i).locus :=
      Bundle.projectiveMap_preimage _ _ _ _
    apply (ratio_eq_iff L _ _ he.le _).mp
    rw [← Bundle.projectiveMap_ratio e.sections e.cover σ i j]
    change X.presheaf.map (homOfLE he.le).op (e.map.appLE _ _ he.ge _) = _
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]
    rw [Scheme.Hom.appLE_eq_app]

/-- Existence for all sufficiently high powers, in the sense of the
original module of sections on the scheme. -/
theorem eventually_embedding (hL : IsAmple X L) (σ : X ⟶ ground)
    [QuasiSeparatedSpace X] [LocallyOfFiniteType σ] :
    ∀ᶠ m : ℕ in atTop, Nonempty (Embedding L σ m) := by
  filter_upwards [(ample L hL).eventually_embedding σ] with m hm
  exact hm.map (ofBundle L)

end UniformSkoda.Polarization.Sheaf
