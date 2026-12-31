module

public import UniformSkoda.Proj.Definitions
public import UniformSkoda.Embedded.Patches

/-!
# Normalized coordinates on the standard affine opens of projective space

Write `A = T[X₀,…,X_{d-1}]` with its usual grading. On `D₊(Xᵢ)` the
sections are the degree-zero part of the localization of `A` at `Xᵢ`.
The homomorphism sending `Xₗ` to `Xₗ / Xᵢ` and fixing coefficients is
surjective, including for arbitrary coefficient rings with zero divisors.
-/

public section
noncomputable section

open MvPolynomial HomogeneousLocalization

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

variable (T : Type*) [CommRing T] {d : ℕ}

@[simp] theorem normalize_C (i : Fin d) (a : T) :
    normalize T i (C a) = algebraMap (grading T d 0) (Affine T i) (constants T d a) :=
  eval₂Hom_C _ _ _

@[simp] theorem normalize_X (i l : Fin d) : normalize T i (X l) = ratio T i l :=
  eval₂Hom_X' _ _ _

@[simp] theorem ratio_self (i : Fin d) : ratio T i i = 1 := by
  apply val_injective
  rw [ratio, Away.val_mk, val_one]
  simp only [pow_one]
  exact Localization.mk_self ⟨_, Submonoid.mem_powers _⟩

private abbrev Full (i : Fin d) :=
  Localization.Away (X i : MvPolynomial (Fin d) T)

private theorem normalize_val (i : Fin d) :
    let v := algebraMap (MvPolynomial (Fin d) T) (Full T i)
    (algebraMap (Affine T i) (Full T i)).comp (normalize T i) =
      eval₂Hom (v.comp C)
        ((Localization.mk 1 ⟨X i, Submonoid.mem_powers _⟩ : Full T i) •
          fun l => v (X l)) := by
  intro v
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, normalize_C, eval₂Hom_C]
    rfl
  · intro l
    rw [RingHom.comp_apply, normalize_X, eval₂Hom_X']
    change (ratio T i l).val =
      Localization.mk 1 _ * Localization.mk (X l) 1
    rw [ratio, Away.val_mk, Localization.mk_mul, one_mul, mul_one]
    simp only [pow_one]

/-- A homogeneous polynomial of degree `n` gives exactly the section
`P / X i ^ n`. -/
theorem normalize_homogeneous (i : Fin d) {P : MvPolynomial (Fin d) T} {n : ℕ}
    (hp : P ∈ grading T d (n • (1 : ℕ))) :
    normalize T i P = Away.mk (grading T d) (mem_one T i) n P hp := by
  let v := algebraMap (MvPolynomial (Fin d) T) (Full T i)
  have hv : eval₂Hom (v.comp C) (fun l => v (X l)) = v := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [eval₂Hom_C, RingHom.comp_apply]
    · intro l
      rw [eval₂Hom_X']
  have hdeg : P.IsHomogeneous n := by
    rw [smul_eq_mul, mul_one] at hp
    exact hp
  apply val_injective
  change ((algebraMap (Affine T i) (Full T i)).comp (normalize T i)) P = _
  rw [normalize_val, Embedded.eval₂_smul hdeg, hv, Away.val_mk]
  change Localization.mk 1 _ ^ n * Localization.mk P 1 = _
  rw [Localization.mk_pow, Localization.mk_mul, one_pow, one_mul, mul_one]
  rfl

theorem normalize_surjective (i : Fin d) : Function.Surjective (normalize T i) := by
  intro x
  obtain ⟨n, P, hP, rfl⟩ := Away.mk_surjective (grading T d) (mem_one T i) x
  exact ⟨P, normalize_homogeneous T i hP⟩

end UniformSkoda.ProjectiveScheme
