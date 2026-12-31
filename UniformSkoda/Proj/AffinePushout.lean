module

public import UniformSkoda.Proj.BaseChange
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Tactic

/-!
# Affine charts of projective space commute with arbitrary base change

Li §1, passage from an absolute projective embedding to a relative
embedding. The two arrows into the new chart ring form a pushout.
The proof exhibits the universal map on coefficients and ratios,
using the degree-zero localization itself. No flatness is required.
-/

public section
noncomputable section

open MvPolynomial HomogeneousLocalization CategoryTheory

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

variable {R T : Type u} [CommRing R] [CommRing T] {A : Type v} [CommRing A]
  (a : R →+* T) {d : ℕ} (i : Fin d)

/-- The normalized coordinates and the coefficients generate the affine ring. -/
theorem affine_hom_ext {f g : Affine T i →+* A}
    (hC : ∀ t : T, f (normalize T i (C t)) = g (normalize T i (C t)))
    (hX : ∀ j, f (ratio T i j) = g (ratio T i j)) : f = g := by
  have he : f.comp (normalize T i) = g.comp (normalize T i) := by
    apply MvPolynomial.ringHom_ext hC
    intro j
    simp only [RingHom.comp_apply, normalize_X, hX j]
  refine RingHom.ext fun y => ?_
  obtain ⟨P, rfl⟩ := normalize_surjective T i y
  exact DFunLike.congr_fun he P

/-- Specialize the chart ring at a polynomial evaluation sending the
distinguished homogeneous coordinate to one. -/
@[expose] def affineEval (φ : MvPolynomial (Fin d) T →+* A) (hφ : φ (X i) = 1) :
    Affine T i →+* A :=
  (Localization.awayLift φ (X i) (by rw [hφ]; exact isUnit_one)).comp
    (algebraMap _ (Localization.Away (X i : MvPolynomial (Fin d) T)))

theorem affineEval_normalize (φ : MvPolynomial (Fin d) T →+* A) (hφ : φ (X i) = 1) :
    (affineEval i φ hφ).comp (normalize T i) = φ := by
  let ψ := Localization.awayLift φ (X i) (by rw [hφ]; exact isUnit_one)
  have hψ (P) : ψ (algebraMap _ (Localization.Away (X i)) P) = φ P :=
    IsLocalization.Away.lift_eq _ (g := φ) _ _
  apply MvPolynomial.ringHom_ext
  · intro t
    rw [RingHom.comp_apply, normalize_C]
    exact hψ (C t)
  · intro j
    rw [RingHom.comp_apply, normalize_X, affineEval, RingHom.comp_apply, ratio,
      HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk'_apply]
    let s : Submonoid.powers (X i : MvPolynomial (Fin d) T) := ⟨X i ^ 1, 1, rfl⟩
    let B := Localization.Away (X i : MvPolynomial (Fin d) T)
    change ψ (IsLocalization.mk' B (X j) s) = _
    have hs : ψ (algebraMap _ B (s : MvPolynomial (Fin d) T)) = 1 := by
      rw [hψ]
      change φ (X i ^ 1) = 1
      rw [pow_one, hφ]
    calc
      _ = ψ (IsLocalization.mk' B (X j) s) * ψ (algebraMap _ B (s : MvPolynomial (Fin d) T)) :=
        by rw [hs, mul_one]
      _ = _ := by rw [← map_mul, IsLocalization.mk'_spec, hψ]

theorem affineEval_C (φ : MvPolynomial (Fin d) T →+* A) (hφ : φ (X i) = 1) (t : T) :
    affineEval i φ hφ (normalize T i (C t)) = φ (C t) :=
  DFunLike.congr_fun (affineEval_normalize i φ hφ) (C t)

theorem affineEval_ratio (φ : MvPolynomial (Fin d) T →+* A) (hφ : φ (X i) = 1) (j : Fin d) :
    affineEval i φ hφ (ratio T i j) = φ (X j) := by
  rw [← normalize_X]
  exact DFunLike.congr_fun (affineEval_normalize i φ hφ) (X j)

theorem changeAffine_C (t : R) :
    changeAffine a i (normalize R i (C t)) = normalize T i (C (a t)) := by
  rw [changeAffine_normalize, MvPolynomial.map_C]

theorem changeAffine_ratio (j : Fin d) :
    changeAffine a i (ratio R i j) = ratio T i j := by
  rw [← normalize_X, changeAffine_normalize, MvPolynomial.map_X, normalize_X]

/-- Compatible specializations determine a map out of the base-changed
affine ring. The test algebra can live in any universe. -/
theorem affine_exists_desc (f : T →+* A) (g : Affine R i →+* A)
    (he : ∀ r, f (a r) = g (normalize R i (C r))) :
    ∃ h : Affine T i →+* A, (∀ t, h (normalize T i (C t)) = f t) ∧
      h.comp (changeAffine a i) = g := by
  let φ := MvPolynomial.eval₂Hom f (fun j => g (ratio R i j))
  have hφ : φ (X i) = 1 := by simp only [φ, eval₂Hom_X', ratio_self, map_one]
  have hc (t) : affineEval i φ hφ (normalize T i (C t)) = f t :=
    (affineEval_C i φ hφ t).trans (eval₂Hom_C _ _ _)
  refine ⟨affineEval i φ hφ, hc, affine_hom_ext i ?_ ?_⟩
  · intro r
    rw [RingHom.comp_apply, changeAffine_C, hc, he]
  · intro j
    rw [RingHom.comp_apply, changeAffine_ratio, affineEval_ratio]
    exact eval₂Hom_X' _ _ _

/-- Standard affine charts of projective space form a pushout of rings
under arbitrary change of the coefficient ring. -/
theorem affine_isPushout :
    IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom ((normalize R i).comp C))
      (CommRingCat.ofHom ((normalize T i).comp C)) (CommRingCat.ofHom (changeAffine a i)) := by
  refine IsPushout.mk' ?_ ?_ ?_
  · exact CommRingCat.hom_ext (RingHom.ext fun r => (changeAffine_C a i r).symm)
  · intro B f g h₁ h₂
    have hC : f.hom.comp ((normalize T i).comp C) = g.hom.comp ((normalize T i).comp C) :=
      congrArg CommRingCat.Hom.hom h₁
    have hX : f.hom.comp (changeAffine a i) = g.hom.comp (changeAffine a i) :=
      congrArg CommRingCat.Hom.hom h₂
    apply CommRingCat.hom_ext
    apply affine_hom_ext (T := T) i
    · exact DFunLike.congr_fun hC
    · intro j
      rw [← changeAffine_ratio a i j]
      exact DFunLike.congr_fun hX (ratio R i j)
  · intro B f g he
    have hfg : f.hom.comp a = g.hom.comp ((normalize R i).comp C) :=
      congrArg CommRingCat.Hom.hom he
    obtain ⟨h, h₁, h₂⟩ := affine_exists_desc a i f.hom g.hom (DFunLike.congr_fun hfg)
    exact ⟨CommRingCat.ofHom h, CommRingCat.hom_ext (RingHom.ext h₁), CommRingCat.hom_ext h₂⟩

end UniformSkoda.ProjectiveScheme
