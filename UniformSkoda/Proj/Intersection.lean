module

public import UniformSkoda.Proj.Coordinates

/-!
# Restricting normalized coordinates to intersections

On the intersection of two affine opens, the two substitutions for a
homogeneous polynomial differ by the corresponding power of the ratio
of the homogeneous coordinates. This identity holds in the section ring.
-/

public section
noncomputable section

open MvPolynomial HomogeneousLocalization

namespace UniformSkoda.ProjectiveScheme
attribute [local instance] MvPolynomial.gradedAlgebra

variable (T : Type*) [CommRing T] {d : ℕ} (j i : Fin d)

/-- Sections on `D₊(XⱼXᵢ)`. -/
abbrev Both := Away (grading T d) (X j * X i)

/-- Restriction from `D₊(Xⱼ)` to `D₊(XⱼXᵢ)`. -/
@[expose] def left : Affine T j →+* Both T j i :=
  awayMap (grading T d) (mem_one T i) rfl

/-- Restriction from `D₊(Xᵢ)` to the same intersection. -/
@[expose] def right : Affine T i →+* Both T j i :=
  awayMap (grading T d) (mem_one T j) (mul_comm (X j) (X i))

/-- Changing coordinates on a standard intersection in degree `n`. -/
theorem change_homogeneous {P : MvPolynomial (Fin d) T} {n : ℕ}
    (hp : P.IsHomogeneous n) :
    (left T j i (ratio T j i)) ^ n * right T j i (normalize T i P) =
      left T j i (normalize T j P) := by
  have hp' : P ∈ grading T d (n • (1 : ℕ)) := by rw [smul_eq_mul, mul_one]; exact hp
  rw [normalize_homogeneous T i hp', normalize_homogeneous T j hp']
  unfold left right ratio
  rw [awayMap_mk, awayMap_mk, awayMap_mk]
  apply val_injective
  simp only [val_mul, val_pow, Away.val_mk, pow_one, Localization.mk_pow, Localization.mk_mul]
  let x : Submonoid.powers (X j * X i : MvPolynomial (Fin d) T) :=
    ⟨X j * X i, Submonoid.mem_powers _⟩
  have hx := Localization.mk_self (x ^ n)
  have ha : (X i * X i) ^ n * (P * X j ^ n) = (X j * X i) ^ n * (P * X i ^ n) := by
    simp only [mul_pow, mul_comm, mul_left_comm, mul_assoc]
  rw [ha]
  change Localization.mk ((↑(x ^ n) : MvPolynomial (Fin d) T) * (P * X i ^ n)) (x ^ n * x ^ n) =
    Localization.mk (P * X i ^ n) (x ^ n)
  rw [← Localization.mk_mul, hx, one_mul]

theorem change_coordinates (l : Fin d) :
    left T j i (ratio T j i) * right T j i (ratio T i l) = left T j i (ratio T j l) := by
  simpa using change_homogeneous T j i (isHomogeneous_X T l)

theorem change_constants (a : T) :
    right T j i (normalize T i (C a)) = left T j i (normalize T j (C a)) := by
  simpa only [pow_zero, one_mul] using change_homogeneous T j i (isHomogeneous_C _ a)

end UniformSkoda.ProjectiveScheme
