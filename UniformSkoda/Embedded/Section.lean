module

public import UniformSkoda.Embedded.Equations
public import UniformSkoda.Forms.Original
public import UniformSkoda.Reduction.Connected

/-!
# Projective fibres and global generators on the affine patches

The standard representatives of a projective point must satisfy the
ideal on every patch which contains the point. A generator of the
canonical module is given on the actual quotient rings, with equality
of restrictions to the intersections. Both descriptions are independent
of any finite choice of equations.
-/

public section
noncomputable section

open Set MvPolynomial
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Embedded

variable {T : Type*} [CommRing T] [Algebra ℂ T] {d k n : ℕ}

/-- All projective points satisfying the given patch ideals above `q`. -/
@[expose] def fibre (J : Patches T d) (q : ComplexPoint T) : Set (Point d) :=
  {x | ∀ i, x ∈ patch i → ∀ P ∈ J i, q.polynomialPoint (lift i x) P = 0}

theorem polynomialPoint_smul (q : ComplexPoint T) (v : Vec d) (c : ℂ)
    {P : MvPolynomial (Fin d) T} (hp : P.IsHomogeneous n) :
    q.polynomialPoint (c • v) P = c ^ n * q.polynomialPoint v P := by
  rw [ComplexPoint.polynomialPoint_eval, ComplexPoint.polynomialPoint_eval]
  exact eval₂_smul hp q.toRingHom v c

theorem fibre_patchIdeal {R : Type*} [CommRing R] [Algebra ℂ R] {s : R}
    (F : AlgebraicFamily s d k) : fibre (patchIdeal F.polynomial) = F.fibre := by
  funext q
  ext x
  constructor
  · intro hx j
    obtain ⟨i, hi⟩ := Projective.cover x
    have h := hx i hi (F.polynomial j) (Ideal.subset_span (Or.inl ⟨j, rfl⟩))
    rw [lift, polynomialPoint_smul q _ _ (F.homogeneous j)] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (inv_ne_zero hi))
  · intro hx i hi
    let a := q.polynomialPoint (lift i x)
    change ∀ P ∈ patchIdeal F.polynomial i, P ∈ RingHom.ker a.toRingHom
    suffices patchIdeal F.polynomial i ≤ RingHom.ker a.toRingHom from fun _ h => this h
    apply Ideal.span_le.mpr
    rintro P (⟨j, rfl⟩ | he)
    · change q.polynomialPoint (lift i x) (F.polynomial j) = 0
      rw [lift, polynomialPoint_smul q _ _ (F.homogeneous j)]
      exact mul_eq_zero_of_right _ (hx j)
    · obtain rfl : P = X i - 1 := he
      change q.polynomialPoint (lift i x) (X i - 1) = 0
      rw [map_sub, ComplexPoint.polynomialPoint_X, lift_self hi, map_one, sub_self]

/-- Coordinate ring of two normalized representatives of a single point. -/
@[expose] def overlapIdeal (J : Patches T d) (i j : Fin d) : Ideal (Overlap.Poly T d) :=
  Ideal.span ((⋃ b, Overlap.block b '' (J (Overlap.idx i j b) : Set _)) ∪ range Overlap.minor)

/-- Restriction of affine functions to either side of the intersection. -/
@[expose] def restrict (J : Patches T d) (i j : Fin d) (b : Bool) :
    Ring J (Overlap.idx i j b) →ₐ[ℂ] Overlap.Poly T d ⧸ overlapIdeal J i j :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ ℂ _).comp (Overlap.block b)) fun g hg =>
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Or.inl (mem_iUnion.mpr ⟨b, g, hg, rfl⟩)))

/-- A trivializing section of the sheaf of top exterior differentials.
The number of differential factors is the total dimension. -/
structure Generator (J : Patches T d) (n : ℕ) where
  form : ∀ i, ⋀[Ring J i]^n Ω[Ring J i⁄ℂ]
  generates : ∀ i, Submodule.span (Ring J i) {form i} = ⊤
  overlap : ∀ i j, pullForm (restrict J i j false) n (form i) =
    pullForm (restrict J i j true) n (form j)

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R}

/-- A change of presentation of the same generator. The affine modules
and the restriction maps agree definitionally. -/
@[expose] def generatorsEquiv (F : AlgebraicFamily s d k) :
    Generator (patchIdeal F.polynomial) n ≃ F.Trivialization n where
  toFun η := ⟨η.form, η.generates, η.overlap⟩
  invFun η := ⟨η.form, η.generates, η.overlap⟩
  left_inv _ := rfl
  right_inv _ := rfl

end UniformSkoda.Embedded
