module

public import UniformSkoda.Punctured.Sections

/-!
# Uniqueness of evaluation from the ambient regular functions

Li §1, (1)–(2). On the standard affine chart of a punctured closed
immersion, every section becomes an ambient polynomial after multiplying
by a power of the parameter. Consequently, values and first derivatives
on ambient polynomials determine the ordered evaluation of a top form.
This argument uses a single affine open and works in any exterior degree.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open UniformSkoda.Reduction UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial
  chartAlgebra affineSectionAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {d n : ℕ} {Z : Scheme.{0}} (f : Z ⟶ (ambient p d).toScheme)
    [IsClosedImmersion f] (hs : p s = 0) (i : Fin d)
    (U : Z.affineOpens) (hU : U.val = domain f s i)

include hs in
/-- Clear the parameter denominator in a section on the original scheme. -/
theorem sectionValue_clear (a : AffineSections (toComplex f) U) :
    ∃ (k : ℕ) (P : MvPolynomial (Fin d) R),
      a * sectionValue f i U (hU.le.trans inf_le_right) (C s) ^ k =
        sectionValue f i U (hU.le.trans inf_le_right) P := by
  have h : U = originalChart f hs i := Subtype.ext (hU.trans (originalChart_eq f hs i).symm)
  subst U
  have : IsLocalization.Away (C s : MvPolynomial (Fin d) R)
      (MvPolynomial (Fin d) (Localization.Away s)) := by
    simpa only [Submonoid.map_powers] using
      (MvPolynomial.isLocalization (σ := Fin d) (Submonoid.powers s) (Localization.Away s))
  obtain ⟨Q, hQ⟩ := evaluate_surjective (embedPart f hs) i (sectionsEquiv f hs i a)
  obtain ⟨k, P, hP⟩ := IsLocalization.Away.surj (C s : MvPolynomial (Fin d) R) Q
  refine ⟨k, P, (sectionsEquiv f hs i).injective ?_⟩
  rw [map_mul, map_pow, sectionsEquiv_eval, sectionsEquiv_eval, ← hQ]
  unfold regularSection
  rw [← map_pow, ← map_mul]
  exact congrArg (evaluate (embedPart f hs) i) hP

include hs in
/-- The parameter is invertible on the restricted chart, so its value is
nonzero at every complex point. -/
theorem sectionValue_parameter_ne_zero
    (x : ComplexPoint (AffineSections (toComplex f) U)) :
    x (sectionValue f i U (hU.le.trans inf_le_right) (C s)) ≠ 0 := by
  have h : U = originalChart f hs i := Subtype.ext (hU.trans (originalChart_eq f hs i).symm)
  subst U
  suffices hu : IsUnit (sectionValue f i (originalChart f hs i) (originalChart_le f hs i)
      (C s)) from (hu.map x).ne_zero
  rw [← sectionsEquiv_symm_eval, regularSection, MvPolynomial.map_C]
  exact (((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).map
    (C (σ := Fin d))).map (evaluate (embedPart f hs) i)).map (sectionsEquiv f hs i).symm

include hs in
/-- Equality of values on ambient polynomials extends over the localized
quotient. This is an equality of complex points on the same affine open. -/
theorem point_eq_of_sectionValue
    (x y : ComplexPoint (AffineSections (toComplex f) U))
    (hx : ∀ P, x (sectionValue f i U (hU.le.trans inf_le_right) P) =
      y (sectionValue f i U (hU.le.trans inf_le_right) P))
    (hn : x (sectionValue f i U (hU.le.trans inf_le_right) (C s)) ≠ 0) :
    x = y := by
  apply AlgHom.ext
  intro a
  obtain ⟨k, P, hP⟩ := sectionValue_clear f hs i U hU a
  have h := hx P
  rw [← hP, map_mul, map_pow, map_mul, map_pow, ← hx] at h
  exact mul_right_cancel₀ (pow_ne_zero k hn) h

include hs in
/-- The Leibniz rule recovers the derivative of a quotient once the
derivatives of its numerator and its denominator are known. -/
theorem tangent_eq_of_sectionValue
    (x : ComplexPoint (AffineSections (toComplex f) U))
    (v v' : TangentDerivation x)
    (hv : ∀ P, v (sectionValue f i U (hU.le.trans inf_le_right) P) =
      v' (sectionValue f i U (hU.le.trans inf_le_right) P))
    (hn : x (sectionValue f i U (hU.le.trans inf_le_right) (C s)) ≠ 0) :
    v = v' := by
  let := x.toAlgebra
  apply Derivation.ext
  intro a
  obtain ⟨k, P, hP⟩ := sectionValue_clear f hs i U hU a
  have h := hv P
  rw [← hP, Derivation.leibniz, Derivation.leibniz,
    Derivation.leibniz_pow, Derivation.leibniz_pow, hv] at h
  have he := add_left_cancel h
  have hn' := pow_ne_zero k hn
  rw [← map_pow] at hn'
  exact mul_left_cancel₀ hn' he

include hs in
/-- On a fixed normalized chart in (2), the prescribed point and frame on
the regular ambient functions determine the coefficient uniquely. -/
theorem evalDifferential_eq_of_sectionValue
    (x y : ComplexPoint (AffineSections (toComplex f) U))
    (v : Fin n → TangentDerivation x) (v' : Fin n → TangentDerivation y)
    (hx : ∀ P, x (sectionValue f i U (hU.le.trans inf_le_right) P) =
      y (sectionValue f i U (hU.le.trans inf_le_right) P))
    (hv : ∀ P j, v j (sectionValue f i U (hU.le.trans inf_le_right) P) =
      v' j (sectionValue f i U (hU.le.trans inf_le_right) P))
    (hn : x (sectionValue f i U (hU.le.trans inf_le_right) (C s)) ≠ 0)
    (η : GlobalGenerator (toComplex f) n) :
    evalDifferential x v (η.form U) = evalDifferential y v' (η.form U) := by
  have h := point_eq_of_sectionValue f hs i U hU x y hx hn
  subst y
  have h' : v = v' := funext fun j =>
    tangent_eq_of_sectionValue f hs i U hU x (v j) (v' j) (fun P => hv P j) hn
  rw [h']

end UniformSkoda.Punctured
