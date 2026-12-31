module

public import UniformSkoda.Forms.FullRank
public import UniformSkoda.Forms.AlgebraEvaluation
public import UniformSkoda.Reduction.AffinePatch

/-!
# Nonvanishing of the pulled-back algebraic form

Li §1, (1)–(2), and §3.1. On a projective affine chart the base
parameter and all entries of the normalized homogeneous lift are values
of regular functions. A nonzero analytic minor thus gives a nonzero
algebraic wedge on the same tangent frame. Any generator of the top
exterior power evaluates nontrivially on this frame, including a form
which only generates locally at the chosen point.
-/

public section

noncomputable section

open Set TopologicalSpace MvPolynomial

namespace UniformSkoda.Reduction.Projective

variable {p q n d k : ℕ} {U : Opens ℂ} {S : Set (bundle U d)} {f : Ambient p q → S}
    {w : Ambient p q} {i : Fin d} {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The regular function representing a coordinate of the affine chart. -/
@[expose] def affinePolynomial (s : R) (i j : Fin d) : MvPolynomial (Fin d) R :=
  if j = i then C s else X j

theorem affinePolynomial_eval (a : ℂ → ComplexPoint R) (s : R)
    (hs : ∀ z ∈ U, a z s = z) (i j : Fin d) (y : bundle U d) :
    ComplexPoint.polynomialPoint (a (parameter y)) (lift i (point y))
      (affinePolynomial s i j) = affine i y.val j := by
  rw [affine_coord_eq, affinePolynomial]
  split
  · rw [ComplexPoint.polynomialPoint_C, hs _ (parameter_mem y)]
  · rw [ComplexPoint.polynomialPoint_X]

variable (h : p + q + 1 = n) (hf : ParametrizesAt (bundle U d) f w)
    (hi : point (f w).val ∈ patch i) (a : ℂ → ComplexPoint R) (s : R)
    (hs : ∀ z ∈ U, a z s = z) (Q : Fin k → MvPolynomial (Fin d) R)
    {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra (patchRing Q i) A]
    (x : ComplexPoint A) (v : Fin n → TangentDerivation x)
    (hv : ∀ r j, v j (algebraMap (patchRing Q i) A (patchMap Q i r)) =
      fderiv ℂ (fun z => ComplexPoint.polynomialPoint (a (parameter (f z).val))
        (lift i (point (f z).val)) r) w (ambientBasis h j))

include hf hi hs hv

/-- Select regular functions whose differentials are independent on
the analytic tangent frame, using the ordered ambient basis. -/
theorem exists_det_affine_derivation_ne_zero :
    ∃ u : Fin n → A, (Matrix.of fun j l => v l (u j)).det ≠ 0 := by
  obtain ⟨l, hl⟩ := exists_det_affine_ne_zero h hf hi
  refine ⟨fun j => algebraMap (patchRing Q i) A (patchMap Q i (affinePolynomial s i (l j))), ?_⟩
  simp only [hv, affinePolynomial_eval a s hs]
  exact hl

/-- Nonvanishing when the form is a generator near the evaluation point. -/
theorem evalDifferential_affine_ne_zero_of_local {η : ⋀[A]^n Ω[A⁄ℂ]}
    (hη : ∀ ζ : ⋀[A]^n Ω[A⁄ℂ], ∃ a b : A, x b ≠ 0 ∧ b • ζ = a • η) :
    evalDifferential x v η ≠ 0 :=
  evalDifferential_ne_zero_of_local x v hη
    (exists_det_affine_derivation_ne_zero h hf hi a s hs Q x v hv)

/-- A generator on the whole punctured affine patch gives a nonzero
coefficient in every full-rank parametrization. -/
theorem evalDifferential_affine_ne_zero {η : ⋀[A]^n Ω[A⁄ℂ]}
    (hη : Submodule.span A {η} = ⊤) : evalDifferential x v η ≠ 0 :=
  evalDifferential_ne_zero x v hη
    (exists_det_affine_derivation_ne_zero h hf hi a s hs Q x v hv)

end UniformSkoda.Reduction.Projective
