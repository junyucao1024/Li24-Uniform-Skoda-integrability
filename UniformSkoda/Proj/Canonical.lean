module

public import UniformSkoda.Proj.CanonicalSections

/-!
# Canonical generators on the original projective scheme

Li §1, equations (1)–(2). A generator consists of top differential
forms on the affine opens of the given scheme, with equality after
restriction by its structure sheaf. For a closed immersion we identify
these data with compatible generating forms on the affine coordinate
quotients. The comparison works for every exterior degree.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra chartAlgebra commonAlgebra

universe u

variable {T : Type u} [CommRing T] [Algebra ℂ T] {d n : ℕ} {Z : Scheme.{u}}
    (f : Z ⟶ Space T d)

/-- A generating exterior form in the section rings of the charts of
the given scheme. The overlap maps are restrictions in its structure
sheaf. Take the total dimension for the degree of a canonical form. -/
structure Generator (f : Z ⟶ Space T d) (n : ℕ) where
  /-- The affine differential forms. -/
  form : ∀ i, ⋀[Γ(Z, chart f i)]^n Ω[Γ(Z, chart f i)⁄ℂ]
  /-- Each such form generates the corresponding exterior power. -/
  generates : ∀ i, Submodule.span Γ(Z, chart f i) {form i} = ⊤
  /-- These forms agree on every common open. -/
  overlap : ∀ i j, pullForm (restrictRight f j i) n (form i) =
    pullForm (restrictLeft f j i) n (form j)

variable [IsClosedImmersion f]

/-- Pullback along the isomorphism from the normalized quotient to the
section ring on the affine chart. -/
@[expose] def chartFormEquiv (i : Fin d) (n : ℕ) :
    (⋀[Embedded.Ring (ideals f) i]^n Ω[Embedded.Ring (ideals f) i⁄ℂ]) ≃
      (⋀[Γ(Z, chart f i)]^n Ω[Γ(Z, chart f i)⁄ℂ]) :=
  pullFormEquiv (chartEquiv f i) n

/-- Compatibility of two forms is preserved and reflected by the
comparison between the quotient rings and the actual section rings. -/
theorem form_overlap_iff (i j : Fin d)
    (η : ⋀[Embedded.Ring (ideals f) i]^n Ω[Embedded.Ring (ideals f) i⁄ℂ])
    (ξ : ⋀[Embedded.Ring (ideals f) j]^n Ω[Embedded.Ring (ideals f) j⁄ℂ]) :
    pullForm (restrictRight f j i) n (chartFormEquiv f i n η) =
        pullForm (restrictLeft f j i) n (chartFormEquiv f j n ξ) ↔
      pullForm (Embedded.switchPatch (compatible f) j i) n η =
        pullForm (Embedded.localize (ideals f) j i) n ξ := by
  have hinj : Function.Injective (pullForm (commonEquiv f j i).toAlgHom n) :=
    (pullFormEquiv (commonEquiv f j i) n).injective
  change pullForm (restrictRight f j i) n (pullForm (chartEquiv f i).toAlgHom n η) =
    pullForm (restrictLeft f j i) n (pullForm (chartEquiv f j).toAlgHom n ξ) ↔ _
  rw [← hinj.eq_iff, pullForm_comp, pullForm_comp, pullForm_comp, pullForm_comp,
    commonEquiv_comp_switchPatch, commonEquiv_comp_localize]

/-- Compare generators first in the localized coordinate rings. -/
@[expose] def localizedGeneratorEquiv (n : ℕ) :
    Generator f n ≃ Embedded.LocalizedGenerator (compatible f) n where
  toFun η :=
    { form := fun i => (chartFormEquiv f i n).symm (η.form i)
      generates := fun i => pullForm_generates (chartEquiv f i).symm (η.generates i)
      overlap := fun i j => by
        apply (form_overlap_iff f i j _ _).mp
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact η.overlap i j }
  invFun η :=
    { form := fun i => chartFormEquiv f i n (η.form i)
      generates := fun i => pullForm_generates (chartEquiv f i) (η.generates i)
      overlap := fun i j => (form_overlap_iff f i j _ _).mpr (η.overlap i j) }
  left_inv η := by
    cases η
    simp only [Equiv.apply_symm_apply]
  right_inv η := by
    cases η
    simp only [Equiv.symm_apply_apply]

/-- The intrinsic generating forms and the algebraic generators used
in the embedded estimate correspond in both directions. -/
@[expose] def generatorEquiv (n : ℕ) : Generator f n ≃ Embedded.Generator (ideals f) n :=
  (localizedGeneratorEquiv f n).trans ((compatible f).generatorEquiv n)

theorem generatorEquiv_form (η : Generator f n) (i : Fin d) :
    (generatorEquiv f n η).form i =
      pullForm (chartEquiv f i).symm.toAlgHom n (η.form i) := rfl

theorem generatorEquiv_symm_form (η : Embedded.Generator (ideals f) n) (i : Fin d) :
    ((generatorEquiv f n).symm η).form i =
      pullForm (chartEquiv f i).toAlgHom n (η.form i) := rfl

theorem nonempty_generator_iff (n : ℕ) :
    Nonempty (Generator f n) ↔ Nonempty (Embedded.Generator (ideals f) n) :=
  (generatorEquiv f n).nonempty_congr

end UniformSkoda.ProjectiveScheme
