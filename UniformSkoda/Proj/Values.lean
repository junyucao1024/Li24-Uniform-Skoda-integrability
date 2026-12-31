module

public import UniformSkoda.Proj.Projection
public import UniformSkoda.Embedded.Section

/-!
# Evaluating projective sections at a complex point

For any choice of a nonzero homogeneous coordinate we evaluate the
degree-zero localization on a representative vector. On the normalized
polynomial ring this gives exactly substitution of the normalized lift.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.ProjectiveScheme
attribute [local instance] MvPolynomial.gradedAlgebra

variable {T : Type*} [CommRing T] [Algebra ℂ T] {d : ℕ}
  (q : ComplexPoint T) (P : Point d)

theorem atAway_mk {g : MvPolynomial (Fin d) T} {e : ℕ}
    (hg : q.polynomialPoint P.rep g ≠ 0) (he : g ∈ grading T d e)
    (n : ℕ) (a : MvPolynomial (Fin d) T) (ha : a ∈ grading T d (n • e)) :
    atAway q P hg (Away.mk (grading T d) he n a ha) =
      q.polynomialPoint P.rep a / q.polynomialPoint P.rep g ^ n := by
  let θ := (q.polynomialPoint P.rep).toRingHom
  let φ := Localization.awayLift θ g (isUnit_iff_ne_zero.mpr hg)
  have hφ (x) : φ (algebraMap _ (Localization.Away g) x) = θ x :=
    IsLocalization.Away.lift_eq g (g := θ) _ _
  rw [atAway, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  apply (eq_div_iff (pow_ne_zero n hg)).mpr
  change φ _ * (θ g) ^ n = θ a
  rw [← map_pow, ← hφ, ← map_mul]
  change φ (Localization.mk a _ * Localization.mk (g ^ n) 1) = _
  let s : Submonoid.powers g := ⟨g ^ n, n, rfl⟩
  have hs : Localization.mk (a * (s : MvPolynomial (Fin d) T)) s =
      Localization.mk a (1 : Submonoid.powers g) := by
    calc
      _ = Localization.mk a 1 * Localization.mk (s : MvPolynomial (Fin d) T) s := by
        rw [Localization.mk_mul, one_mul]
      _ = _ := by rw [Localization.mk_self, mul_one]
  rw [Localization.mk_mul, mul_one, hs]
  exact hφ a

theorem atAway_restrict {g h x : MvPolynomial (Fin d) T} {e l : ℕ}
    (hg : q.polynomialPoint P.rep g ≠ 0) (hx : q.polynomialPoint P.rep x ≠ 0)
    (he : g ∈ grading T d e) (hl : h ∈ grading T d l) (hgh : x = g * h) :
    (atAway q P hx).comp (awayMap (grading T d) hl hgh) = atAway q P hg := by
  apply RingHom.ext
  intro a
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective (grading T d) he a
  rw [RingHom.comp_apply, awayMap_mk, atAway_mk, atAway_mk, hgh, map_mul, map_mul,
    map_pow, mul_pow]
  have hh : q.polynomialPoint P.rep h ≠ 0 := by
    rw [hgh, map_mul] at hx
    exact right_ne_zero_of_mul hx
  exact mul_div_mul_right _ _ (pow_ne_zero n hh)

variable {P} {i : Fin d}

/-- Evaluation on the `i`-th standard open. -/
@[expose] def atChart (hi : P ∈ patch i) : Affine T i →+* ℂ :=
  atAway q P (g := X i) (by rw [ComplexPoint.polynomialPoint_X]; exact hi)

theorem atChart_normalize (hi : P ∈ patch i) :
    (atChart q hi).comp (normalize T i) = (q.polynomialPoint (lift i P)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    have hc : C c ∈ grading T d (0 • (1 : ℕ)) := isHomogeneous_C _ _
    change atChart q hi (normalize T i (C c)) = q.polynomialPoint (lift i P) (C c)
    rw [normalize_homogeneous T i hc, atChart, atAway_mk, pow_zero, div_one,
      ComplexPoint.polynomialPoint_C, ComplexPoint.polynomialPoint_C]
  · intro j
    change atChart q hi (normalize T i (X j)) = q.polynomialPoint (lift i P) (X j)
    rw [normalize_X, ratio, atChart, atAway_mk, ComplexPoint.polynomialPoint_X,
      ComplexPoint.polynomialPoint_X, ComplexPoint.polynomialPoint_X, pow_one,
      lift, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem atChart_apply (hi : P ∈ patch i) (g : MvPolynomial (Fin d) T) :
    atChart q hi (normalize T i g) = q.polynomialPoint (lift i P) g :=
  DFunLike.congr_fun (atChart_normalize q hi) g

end UniformSkoda.ProjectiveScheme
