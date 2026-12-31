module

public import UniformSkoda.Forms.OverlapPoint
public import UniformSkoda.Forms.AlgebraProjective

/-!
# Analytic realization of a trivializing algebraic top form

Li, §1 and §3.1. We start with generators of exterior powers of Kähler
differentials on the punctured affine patches. Agreement on the overlap
rings gives equality on every analytic parametrization. On the closure
of the family we obtain local expressions with holomorphic numerator
and a power of the base parameter as denominator.
-/

public section
noncomputable section

open Set MvPolynomial Filter Topology
open scoped ContDiff Manifold

namespace UniformSkoda.Reduction.Projective

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k n p q : ℕ}
  (A : CurveChart s) {Q : Fin k → MvPolynomial (Fin d) R} {b : Fin k → ℕ}
  (hb : ∀ j, (Q j).IsHomogeneous (b j))

local notation "S₀" => Equations.zeroLocus (Equations.ofPolynomials (U := A.U) A.chart A.holomorphic Q hb)

namespace Overlap

/-- Equality after algebraic restriction implies equality of the two
complex coefficients, in the same parametrization through the overlap. -/
theorem coefficient_eq (i j : Fin d)
    (P P' : AlgebraicPatch (MvPolynomial (Fin d) R) n)
    (he : pullForm (restriction Q i j false s) n
        (P.value (S := patchAway Q s i) (patchParameter Q i s) (patchMap Q i)) =
      pullForm (restriction Q i j true s) n
        (P'.value (S := patchAway Q s j) (patchParameter Q j s) (patchMap Q j)))
    (hd : p + q + 1 = n) (f : Ambient p q → S₀) {w}
    (hf : ParametrizesAt (bundle A.U d) f w) (ht : parameter (f w).val ≠ 0)
    (hi : point (f w).val ∈ patch i) (hj : point (f w).val ∈ patch j) :
    (P.toFormPatch (patchEv A i)).coefficient parameter hd (Subtype.val ∘ f) w =
      (P'.toFormPatch (patchEv A j)).coefficient parameter hd (Subtype.val ∘ f) w := by
  obtain ⟨x, v, hx, hv, hs⟩ := exists_frame A Q hb i j hd f hf ht hi hj
  have h (c : Bool) (W : AlgebraicPatch (MvPolynomial (Fin d) R) n) :
      (W.toFormPatch (patchEv A (idx i j c))).coefficient parameter hd (Subtype.val ∘ f) w =
        evalDifferential x v (pullForm (restriction Q i j c s) n
          (W.value (patchParameter Q (idx i j c) s) (patchMap Q (idx i j c)))) := by
    rw [pull_value Q i j c s W, ← W.toFormPatch_map (block c) (ev A i j)
      (patchEv A (idx i j c)) (ev_block A i j c)]
    exact (W.map (block c)).coefficient_eq_eval hd (base Q i j s) (proj Q i j)
      (ev A i j) parameter (Subtype.val ∘ f) (differentiableAt_ev A i j hf hi hj) x v hx hv hs
  exact (h false P).trans ((congrArg (evalDifferential x v) he).trans (h true P').symm)

end Overlap

namespace TopForm

variable (η : TopForm Q s n)

/-- Choose a finite wedge expression on one affine patch before
restriction to the equations and localization. -/
def expression (i : Fin d) : AlgebraicPatch (MvPolynomial (Fin d) R) n :=
  (exists_algebraicPatch (patchParameter Q i s) (patchMap Q i)
    (patchMap_surjective Q i) (η.form i)).choose

theorem expression_value (i : Fin d) :
    (η.expression i).value (patchParameter Q i s) (patchMap Q i) = η.form i :=
  (exists_algebraicPatch (patchParameter Q i s) (patchMap Q i)
    (patchMap_surjective Q i) (η.form i)).choose_spec

theorem expression_compatible (i j : Fin d)
    (hd : p + q + 1 = n) (f : Ambient p q → S₀) {w}
    (hf : ParametrizesAt (bundle A.U d) f w) (ht : parameter (f w).val ≠ 0)
    (hi : point (f w).val ∈ patch i) (hj : point (f w).val ∈ patch j) :
    ((η.expression i).toFormPatch (patchEv A i)).coefficient parameter hd (Subtype.val ∘ f) w =
      ((η.expression j).toFormPatch (patchEv A j)).coefficient parameter hd (Subtype.val ∘ f) w := by
  refine Overlap.coefficient_eq A hb i j _ _ ?_ hd f hf ht hi hj
  rw [η.expression_value, η.expression_value]
  exact η.overlap i j

theorem expression_nonzero (i : Fin d) (hd : p + q + 1 = n) (f : Ambient p q → S₀) {w}
    (hf : ParametrizesAt (bundle A.U d) f w) (ht : parameter (f w).val ≠ 0)
    (hi : point (f w).val ∈ patch i) :
    ((η.expression i).toFormPatch (patchEv A i)).coefficient parameter hd (Subtype.val ∘ f) w ≠ 0 := by
  refine patch_coefficient_ne_zero A Q hb i _ ?_ hd f hf ht hi
  rw [η.expression_value]
  exact η.generates i

/-- The analytic form obtained from the algebraic trivialization.
The chosen affine chart at each point is used only to display a local
expression. The form is independent of that choice. -/
def canonical : CanonicalForm (bundle A.U d) S₀ parameter n where
  domain x := affineOpen A.U (Projective.cover (point x.val)).choose
  isOpen _ := (affineOpen A.U _).isOpen
  mem x := (Projective.cover (point x.val)).choose_spec
  patch x := let i := (Projective.cover (point x.val)).choose
             (η.expression i).toFormPatch (patchEv A i)
  analytic_a _ := analytic_patch_a A _ _
  analytic_coord _ := analytic_patch_coord A _ _
  compatible _ _ _ _ hd f _ := η.expression_compatible A hb _ _ hd f
  nowhere_zero _ _ _ hd f _ := η.expression_nonzero A hb _ hd f

/-- The analytic coefficient is the algebraic section evaluated in the
tangent frame determined by the parametrization, in any chart containing
the point. No numerator representation occurs in the conclusion. -/
theorem coefficient_eq_eval (i : Fin d) (hd : p + q + 1 = n)
    (f : Ambient p q → S₀) {w} (hf : ParametrizesAt (bundle A.U d) f w)
    (ht : parameter (f w).val ≠ 0) (hi : point (f w).val ∈ patch i)
    (x : ComplexPoint (patchAway Q s i)) (v : Fin n → TangentDerivation x)
    (hx : ∀ r, x (algebraMap _ _ (patchMap Q i r)) = patchEv A i (f w).val r)
    (hv : ∀ r j, v j (algebraMap _ _ (patchMap Q i r)) =
      fderiv ℂ (fun z => patchEv A i (f z).val r) w (ambientBasis hd j)) :
    (η.canonical A hb).coefficient hd f w = evalDifferential x v (η.form i) := by
  have hs : x (algebraMap _ _ (patchParameter Q i s)) = parameter (f w).val :=
    (hx (C s)).trans (patchEv_parameter A i _)
  refine (η.expression_compatible A hb _ i hd f hf ht
    (Projective.cover (point (f w).val)).choose_spec hi).trans ?_
  rw [← η.expression_value i]
  exact (η.expression i).coefficient_eq_eval hd (patchParameter Q i s) (patchMap Q i)
    (patchEv A i) parameter (Subtype.val ∘ f) (differentiableAt_patchEv A i hf hi) x v hx hv hs

end TopForm
end UniformSkoda.Reduction.Projective
