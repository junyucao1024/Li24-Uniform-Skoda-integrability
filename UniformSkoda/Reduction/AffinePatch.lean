module

public import UniformSkoda.Reduction.PolynomialFamily
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The affine coordinate ring of a projective patch

On the patch `Xᵢ ≠ 0` the normalized lift satisfies `Xᵢ = 1`. A projective
point on the family therefore gives an evaluation homomorphism on the
affine coordinate ring. This also identifies regular functions on the
punctured patch with the corresponding fractions of holomorphic functions.
-/

public section
noncomputable section

open Set TopologicalSpace MvPolynomial

namespace UniformSkoda.Reduction.Projective

variable {R : Type*} [CommRing R] {d k : ℕ} (Q : Fin k → MvPolynomial (Fin d) R)
    (i : Fin d)

/-- The equations on the normalized slice of the affine cone. -/
@[expose] def patchIdeal : Ideal (MvPolynomial (Fin d) R) :=
  Ideal.span (Set.range Q ∪ {X i - 1})

/-- The affine coordinate ring of `Xᵢ ≠ 0` in the projective family. -/
abbrev patchRing := MvPolynomial (Fin d) R ⧸ patchIdeal Q i

variable [Algebra ℂ R]

/-- The canonical presentation of the patch as a quotient. -/
@[expose] def patchMap : MvPolynomial (Fin d) R →ₐ[ℂ] patchRing Q i :=
  Ideal.Quotient.mkₐ ℂ _

theorem patchMap_surjective : Function.Surjective (patchMap Q i) :=
  Ideal.Quotient.mkₐ_surjective _ _

theorem patchMap_eq_zero (j : Fin k) : patchMap Q i (Q j) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨j, rfl⟩))

theorem patchMap_X : patchMap Q i (X i) = 1 := by
  rw [← sub_eq_zero, ← map_one (patchMap Q i), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))

/-- The image of the base parameter in the affine coordinate ring. -/
@[expose] def patchParameter (s : R) : patchRing Q i := patchMap Q i (C s)

namespace Equations

variable {U : Opens ℂ} (a : ℂ → ComplexPoint R)
    (ha : ∀ z ∈ U, ComplexPoint.HolomorphicAt a z)
    (Q : Fin k → MvPolynomial (Fin d) R) {b : Fin k → ℕ}
    (hb : ∀ j, (Q j).IsHomogeneous (b j))
    {x : bundle U d} (hx : x ∈ (ofPolynomials a ha Q hb).zeroLocus)
    {i : Fin d} (hi : point x ∈ patch i)

include hx hi in
theorem patchIdeal_le_ker :
    patchIdeal Q i ≤ RingHom.ker (ComplexPoint.polynomialPoint
      (a (parameter x)) (lift i (point x))).toRingHom := by
  apply Ideal.span_le.mpr
  intro g hg
  change ComplexPoint.polynomialPoint (a (parameter x)) (lift i (point x)) g = 0
  rcases hg with ⟨j, rfl⟩ | rfl
  · change (ofPolynomials a ha Q hb).polynomial j (parameter x, lift i (point x)) = 0
    rw [lift, (ofPolynomials a ha Q hb).homogeneous j _ (parameter_mem x), hx j, mul_zero]
  · rw [map_sub, ComplexPoint.polynomialPoint_X, lift_self hi, map_one, sub_self]

/-- Evaluation on the affine patch of the projective family at the
point `x`, with the `i`-th homogeneous coordinate normalized to one. -/
@[expose] def patchPoint (hx : x ∈ (ofPolynomials a ha Q hb).zeroLocus)
    (hi : point x ∈ patch i) : ComplexPoint (patchRing Q i) :=
  Ideal.Quotient.liftₐ _ (ComplexPoint.polynomialPoint (a (parameter x)) (lift i (point x)))
    (fun _ hg => patchIdeal_le_ker a ha Q hb hx hi hg)

@[simp]
theorem patchPoint_map (g : MvPolynomial (Fin d) R) :
    patchPoint a ha Q hb hx hi (patchMap Q i g) =
    ComplexPoint.polynomialPoint (a (parameter x)) (lift i (point x)) g := by
  exact DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (patchIdeal Q i)
    (ComplexPoint.polynomialPoint (a (parameter x)) (lift i (point x)))
    (fun _ hg => patchIdeal_le_ker a ha Q hb hx hi hg)) g

theorem patchPoint_C (r : R) :
    patchPoint a ha Q hb hx hi (patchMap Q i (C r)) = a (parameter x) r := by simp

theorem patchPoint_X (j : Fin d) :
    patchPoint a ha Q hb hx hi (patchMap Q i (X j)) = lift i (point x) j := by simp

@[simp]
theorem patchPoint_parameter (s : R) :
    patchPoint a ha Q hb hx hi (patchParameter Q i s) = a (parameter x) s :=
  patchPoint_C a ha Q hb hx hi s

/-- Over the punctured base, evaluation extends uniquely to the
localization at the base parameter. -/
theorem exists_patchPoint_away (s : R) (hs : a (parameter x) s ≠ 0) :
    ∃! q : ComplexPoint (Localization.Away (patchParameter Q i s)),
      ComplexPoint.restrict (patchRing Q i) q = patchPoint a ha Q hb hx hi := by
  obtain ⟨q, hq⟩ := ComplexPoint.exists_point_away (patchParameter Q i s)
    (patchPoint a ha Q hb hx hi) (by rw [patchPoint_parameter]; exact hs)
  exact ⟨q, hq, fun _ hp => ComplexPoint.restrict_away_injective _ (hp.trans hq.symm)⟩

end Equations

end UniformSkoda.Reduction.Projective
