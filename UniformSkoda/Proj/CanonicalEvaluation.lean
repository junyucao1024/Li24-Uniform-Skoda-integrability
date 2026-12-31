module

public import UniformSkoda.Proj.Canonical
public import UniformSkoda.Embedded.Estimate
public import UniformSkoda.Forms.PointPullback

/-!
# Computing the graph coefficient in the section rings

Li §1, (1)–(2). Evaluate the local canonical form of the given scheme
at a complex point on the ordered tangent frame of a parametrization.
The result agrees with evaluation in the normalized quotient rings
under the canonical equivalence of generators.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra chartAlgebra

universe u

variable {R : Type u} [CommRing R] [Algebra ℂ R] {s : R} {d n a b : ℕ}
    {Z : Scheme.{u}} (f : Z ⟶ Space (Localization.Away s) d)

/-- The section on the given scheme obtained from an ambient polynomial
whose coefficients are regular before removal of the marked point. -/
@[expose] def regularSection (i : Fin d) (P : MvPolynomial (Fin d) R) : Γ(Z, chart f i) :=
  evaluate f i (MvPolynomial.map (algebraMap R (Localization.Away s)) P)

/-- The differential form on the affine open is evaluated on an ordered
frame of derivations of the section ring at a complex point. Its point
and frame are specified on regular ambient polynomials. -/
@[expose] def HasSectionCoefficient (A : CurveChart s) (η : Generator f (n + 1))
    (h : a + b + 1 = n + 1) (g : Ambient a b → ℂ × Point d) (w : Ambient a b)
    (c : ℂ) : Prop :=
  ∃ i : Fin d, (g w).2 ∈ patch i ∧
    ∃ (x : ComplexPoint Γ(Z, chart f i)) (v : Fin (n + 1) → TangentDerivation x),
    (∀ P, x (regularSection f i P) = Paper.regularValue A i P (g w)) ∧
    (∀ P j, v j (regularSection f i P) =
      fderiv ℂ (Paper.regularValue A i P ∘ g) w (ambientBasis h j)) ∧
    evalDifferential x v (η.form i) = c

variable [IsClosedImmersion f]

theorem chartEquiv_regularClass (i : Fin d) (P : MvPolynomial (Fin d) R) :
    chartEquiv f i (Embedded.regularClass (ideals f) i P) = regularSection f i P := rfl

theorem chartEquiv_symm_regularSection (i : Fin d) (P : MvPolynomial (Fin d) R) :
    (chartEquiv f i).symm (regularSection f i P) = Embedded.regularClass (ideals f) i P := by
  rw [← chartEquiv_regularClass, AlgEquiv.symm_apply_apply]

/-- Passing to the coordinate quotient changes neither the ordered
tangent evaluation nor the coefficient of the given section. -/
theorem hasSectionCoefficient_iff (A : CurveChart s) (η : Generator f (n + 1))
    (h : a + b + 1 = n + 1) (g : Ambient a b → ℂ × Point d) (w : Ambient a b)
    (c : ℂ) :
    HasSectionCoefficient f A η h g w c ↔
      Embedded.HasCoefficient A (generatorEquiv f (n + 1) η) h g w c := by
  constructor
  · rintro ⟨i, hi, x, v, hx, hv, he⟩
    let φ := (chartEquiv f i).toAlgHom
    refine ⟨i, hi, x.comp φ, fun j => (v j).pullback φ, ?_, ?_, ?_⟩
    · intro P
      exact (congrArg x (chartEquiv_regularClass f i P)).trans (hx P)
    · intro P j
      exact (congrArg (v j) (chartEquiv_regularClass f i P)).trans (hv P j)
    · refine (evalDifferential_pullForm φ x v _).trans ?_
      rw [← generatorEquiv_symm_form, Equiv.symm_apply_apply]
      exact he
  · rintro ⟨i, hi, x, v, hx, hv, he⟩
    let φ := (chartEquiv f i).symm.toAlgHom
    refine ⟨i, hi, x.comp φ, fun j => (v j).pullback φ, ?_, ?_, ?_⟩
    · intro P
      exact (congrArg x (chartEquiv_symm_regularSection f i P)).trans (hx P)
    · intro P j
      exact (congrArg (v j) (chartEquiv_symm_regularSection f i P)).trans (hv P j)
    · rw [generatorEquiv_form] at he
      exact (evalDifferential_pullForm φ x v (η.form i)).trans he

end UniformSkoda.ProjectiveScheme
