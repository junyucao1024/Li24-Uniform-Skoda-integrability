module

public import UniformSkoda.Algebraic
public import UniformSkoda.Forms.PointPullback

/-!
# Evaluating the original canonical section in projective coordinates

The algebraic coefficient in a parametrization is the value of the given
section on its ordered tangent frame. Test the point and its derivations
on polynomials regular before removal of the marked point. These suffice
since derivatives of all fractions are determined by the quotient rule.
We identify the resulting scalar with the coefficient of the analytic
form used to construct the measure.
-/

public section
noncomputable section

open Set Filter Topology MvPolynomial
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Paper

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k n p q : ℕ}

/-- A regular ambient polynomial as a function on an original affine patch. -/
@[expose] def regularClass (F : AlgebraicFamily s d k) (i : Fin d)
    (P : MvPolynomial (Fin d) R) : patchRing F.polynomial i :=
  patchMap F.polynomial i (MvPolynomial.map (algebraMap R (Localization.Away s)) P)

/-- Evaluate a polynomial on the normalized representative at the given base point. -/
@[expose] def regularValue (A : CurveChart s) (i : Fin d) (P : MvPolynomial (Fin d) R)
    (y : ℂ × Point d) : ℂ :=
  ComplexPoint.polynomialPoint (A.chart y.1) (lift i y.2) P

/-- Value of the algebraic form in local coordinates. The point and the
ordered tangent derivations are specified on all regular polynomial
functions. No extension to the central fibre is used. -/
@[expose] def HasCoefficient (A : CurveChart s) {F : AlgebraicFamily s d k}
    (η : F.Trivialization (n + 1)) (h : p + q + 1 = n + 1)
    (f : Ambient p q → ℂ × Point d) (w : Ambient p q) (a : ℂ) : Prop :=
  ∃ i : Fin d, (f w).2 ∈ patch i ∧
    ∃ (x : ComplexPoint (patchRing F.polynomial i))
      (v : Fin (n + 1) → TangentDerivation x),
    (∀ P, x (regularClass F i P) = regularValue A i P (f w)) ∧
    (∀ P j, v j (regularClass F i P) =
      fderiv ℂ (regularValue A i P ∘ f) w (ambientBasis h j)) ∧
    evalDifferential x v (η.form i) = a

variable {A : CurveChart s} {F : AlgebraicFamily s d k}
    {η : F.Trivialization (n + 1)} {h : p + q + 1 = n + 1}

/-- Only the germ of the parametrization is relevant. -/
theorem HasCoefficient.congr {f g : Ambient p q → ℂ × Point d} {w} {a : ℂ}
    (ha : HasCoefficient A η h f w a) (he : f =ᶠ[𝓝 w] g) :
    HasCoefficient A η h g w a := by
  obtain ⟨i, hi, x, v, hx, hv, hval⟩ := ha
  refine ⟨i, he.eq_of_nhds ▸ hi, x, v, fun P => (hx P).trans
    (congrArg (regularValue A i P) he.eq_of_nhds), ?_, hval⟩
  intro P j
  rw [← (he.fun_comp (regularValue A i P)).fderiv_eq]
  exact hv P j

/-- The graph coefficient of the constructed form is the unique scalar
obtained by evaluating the original algebraic trivialization. -/
theorem hasCoefficient_iff (A : CurveChart s) (η : F.Trivialization (n + 1))
    (h : p + q + 1 = n + 1) (f : Ambient p q → (F.equations A).zeroLocus) {w}
    (hf : ParametrizesAt (bundle A.U d) f w) (ht : parameter (f w).val ≠ 0) {a : ℂ} :
    HasCoefficient A η h (fun z => (f z).val.val) w a ↔
      (η.analyticForm A).coefficient h f w = a := by
  constructor
  · rintro ⟨i, hi, x, v, hx, hv, he⟩
    let φ := (F.patchEquiv i).toAlgHom
    let y := x.comp φ
    let u := fun j => (v j).pullback φ
    have hy (P : MvPolynomial (Fin d) R) :
        y (algebraMap _ _ (patchMap F.numerator i P)) = patchEv A i (f w).val P :=
      (congrArg x (F.patchEquiv_apply i P)).trans (hx P)
    have hu (P : MvPolynomial (Fin d) R) (j : Fin (n + 1)) :
        u j (algebraMap _ _ (patchMap F.numerator i P)) =
          fderiv ℂ (fun z => patchEv A i (f z).val P) w (ambientBasis h j) :=
      (congrArg (v j) (F.patchEquiv_apply i P)).trans (hv P j)
    refine (η.toTopForm.coefficient_eq_eval A F.homogeneous_numerator i h f hf ht hi
      y u hy hu).trans ?_
    exact (evalDifferential_pullForm φ x v (η.toTopForm.form i)).trans
      ((congrArg (evalDifferential x v) (η.recover_form i)).trans he)
  · intro he
    obtain ⟨i, hi⟩ := Projective.cover (point (f w).val)
    obtain ⟨x, v, hx, hv, _⟩ := exists_patch_tangentFrame A F.numerator F.homogeneous_numerator
      i h f hf ht hi
    let φ := (F.patchEquiv i).symm.toAlgHom
    refine ⟨i, hi, x.comp φ, fun j => (v j).pullback φ, ?_, ?_, ?_⟩
    · intro P
      exact (congrArg x (F.patchEquiv_symm_map i P)).trans (hx P)
    · intro P j
      exact (congrArg (v j) (F.patchEquiv_symm_map i P)).trans (hv P j)
    · exact (evalDifferential_pullForm φ x v (η.form i)).trans
        ((η.toTopForm.coefficient_eq_eval A F.homogeneous_numerator i h f hf ht hi
          x v hx hv).symm.trans he)

end UniformSkoda.Paper
