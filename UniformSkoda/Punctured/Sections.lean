module

public import UniformSkoda.Punctured.Restriction
public import UniformSkoda.Proj.CanonicalEvaluation
import UniformSkoda.Proj.BaseChangeSection

/-!
# Affine evaluation in the original punctured scheme

A regular polynomial with coefficients on the curve defines a section
by the original projective embedding. On the open where the parameter
is invertible this is precisely evaluation of its image under change of
scalars. The comparison also identifies the given global top form.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open UniformSkoda.Reduction UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra chartAlgebra affineSectionAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {d n : ℕ} {Z : Scheme.{0}} (f : Z ⟶ (ambient p d).toScheme)

/-- The normalized polynomial on an affine open of the original scheme.
The condition on `U` is simply that `X i ≠ 0` throughout this open. -/
@[expose] def sectionValue (i : Fin d) (U : Z.affineOpens)
    (h : U.val ≤ chart (embedding f) i) (P : MvPolynomial (Fin d) R) :
    AffineSections (toComplex f) U :=
  ((embedding f).appLE (standard R i) U.val h).hom (sectionMap R i P)

private theorem appLE_same {X Y : Scheme.{0}} {a b : X ⟶ Y}
    {U : Y.Opens} {V : X.Opens} {ha : V ≤ a ⁻¹ᵁ U} {hb : V ≤ b ⁻¹ᵁ U}
    (h : a = b) : a.appLE U V ha = b.appLE U V hb := by subst b; rfl

variable (hs : p s = 0) [IsClosedImmersion f]

theorem originalChart_le (i : Fin d) :
    (originalChart f hs i).val ≤ chart (embedding f) i :=
  (originalChart_eq f hs i).le.trans inf_le_right

/-- The square of section rings for the restriction of the embedding. -/
theorem section_square (i : Fin d) :
    (embedding f).appLE (standard R i) _ (originalChart_le f hs i) ≫
      ((includePart f hs).appIso (chart (embedPart f hs) i)).hom =
    (changeBase (algebraMap R (Localization.Away s)) d).appLE
        (standard R i) (standard (Localization.Away s) i)
        (changeBase_preimage_standard _ i).ge ≫
      (embedPart f hs).app (standard (Localization.Away s) i) := by
  erw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE,
    (embedPart f hs).app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact appLE_same (includePart_embedding f hs)

/-- Isomorphism induced on the chart by restriction of the family. -/
abbrev sectionsEquiv (i : Fin d) :=
  chartImageEquiv (includePart f hs) (embedPart f hs) (includePart_toComplex f hs) i

theorem sectionsEquiv_eval (i : Fin d) (P : MvPolynomial (Fin d) R) :
    sectionsEquiv f hs i (sectionValue f i (originalChart f hs i) (originalChart_le f hs i) P) =
      regularSection (embedPart f hs) i P := by
  have he := ConcreteCategory.congr_hom (section_square f hs i) (sectionMap R i P)
  exact he.trans (congrArg (embedPart f hs |>.app (standard (Localization.Away s) i) |>.hom)
    (changeBase_sectionMap (algebraMap R (Localization.Away s)) i P))

theorem sectionsEquiv_symm_eval (i : Fin d) (P : MvPolynomial (Fin d) R) :
    (sectionsEquiv f hs i).symm (regularSection (embedPart f hs) i P) =
      sectionValue f i (originalChart f hs i) (originalChart_le f hs i) P := by
  rw [← sectionsEquiv_eval, AlgEquiv.symm_apply_apply]

theorem restrictGenerator_form (η : GlobalGenerator (toComplex f) n) (i : Fin d) :
    (restrictGenerator f hs η).form i = pullForm (sectionsEquiv f hs i).toAlgHom n
      (η.form (originalChart f hs i)) :=
  η.restrict_apply _ _ _ i

theorem restrictGenerator_form_symm (η : GlobalGenerator (toComplex f) n) (i : Fin d) :
    pullForm (sectionsEquiv f hs i).symm.toAlgHom n ((restrictGenerator f hs η).form i) =
      η.form (originalChart f hs i) := by
  rw [restrictGenerator_form]
  exact (pullFormEquiv (sectionsEquiv f hs i) n).symm_apply_apply _

end UniformSkoda.Punctured
