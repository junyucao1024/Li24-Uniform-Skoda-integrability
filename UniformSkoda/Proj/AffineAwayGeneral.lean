module

public import UniformSkoda.Proj.Coordinates
public import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Localization of the degree-zero rings on standard opens

Suppose a homomorphism of standard affine coordinate rings commutes with
normalization and the coefficient map inverts a parameter. If that map of
coefficients is a localization, so is the homomorphism on affine rings.
We can clear denominators in the polynomial ring. To detect equality after
base change, use homogeneous representatives and absorb the extra powers
of the chosen coordinate by normalizing it to one. The argument also
works for coefficient rings with zero divisors.
-/

public section
noncomputable section

open MvPolynomial HomogeneousLocalization

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    {d : ℕ} (s : R) [IsLocalization.Away s T] (i : Fin d)

private theorem polynomial_away :
    IsLocalization.Away (C s : MvPolynomial (Fin d) R) (MvPolynomial (Fin d) T) := by
  simpa only [Submonoid.map_powers] using
    (MvPolynomial.isLocalization (σ := Fin d) (Submonoid.powers s) T)

private theorem map_mem_grading {n : ℕ} {P : MvPolynomial (Fin d) R}
    (hp : P ∈ grading R d n) : MvPolynomial.map (algebraMap R T) P ∈ grading T d n :=
  (show P.IsHomogeneous n from hp).map (algebraMap R T)

variable (φ : Affine R i →+* Affine T i)
    (hφ : ∀ P, φ (normalize R i P) = normalize T i (MvPolynomial.map (algebraMap R T) P))

include hφ in
private theorem affine_away_eq (x y : Affine R i) (he : φ x = φ y) :
    ∃ n : ℕ, normalize R i (C s) ^ n * x = normalize R i (C s) ^ n * y := by
  have := polynomial_away (T := T) (d := d) s
  obtain ⟨n, P, hp, rfl⟩ := Away.mk_surjective (grading R d) (mem_one R i) x
  obtain ⟨m, Q, hq, rfl⟩ := Away.mk_surjective (grading R d) (mem_one R i) y
  rw [← normalize_homogeneous R i hp, ← normalize_homogeneous R i hq] at he ⊢
  rw [hφ, hφ, normalize_homogeneous T i (map_mem_grading hp),
    normalize_homogeneous T i (map_mem_grading hq)] at he
  have h := congrArg (fun v : Affine T i => v.val) he
  simp only [Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := h
  have hk' : algebraMap _ (MvPolynomial (Fin d) T) (X i ^ k * (X i ^ m * P)) =
      algebraMap _ (MvPolynomial (Fin d) T) (X i ^ k * (X i ^ n * Q)) := by
    simpa only [MvPolynomial.algebraMap_def, map_mul, map_pow, map_X] using hk
  obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq (C s) hk'
  exact ⟨l, by simpa only [map_mul, map_pow, normalize_X, ratio_self, one_pow, one_mul]
    using congrArg (normalize R i) hl⟩

include hφ in
/-- Localization of the coefficient ring commutes with the standard
affine open of projective space for any map preserving the normalized
polynomial sections. -/
theorem affine_isLocalization_of_normalize :
    letI := φ.toAlgebra
    IsLocalization.Away (normalize R i (C s)) (Affine T i) := by
  let := φ.toAlgebra
  have := polynomial_away (T := T) (d := d) s
  refine IsLocalization.Away.mk _ ?_ ?_ (affine_away_eq s i φ hφ)
  · change IsUnit (φ (normalize R i (C s)))
    rw [hφ]
    exact (IsLocalization.Away.algebraMap_isUnit (S := MvPolynomial (Fin d) T)
      (C s : MvPolynomial (Fin d) R)).map (normalize T i)
  · intro z
    obtain ⟨P, rfl⟩ := normalize_surjective T i z
    obtain ⟨n, Q, hq⟩ := IsLocalization.Away.surj (C s : MvPolynomial (Fin d) R) P
    refine ⟨n, normalize R i Q, ?_⟩
    change normalize T i P * φ (normalize R i (C s)) ^ n = φ (normalize R i Q)
    rw [hφ, hφ, ← map_pow, ← map_mul]
    exact congrArg (normalize T i) hq

end UniformSkoda.ProjectiveScheme
