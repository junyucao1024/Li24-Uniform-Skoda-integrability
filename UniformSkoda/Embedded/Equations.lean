module

public import UniformSkoda.Embedded.Patches
public import UniformSkoda.Reduction.AlgebraicFamily
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic

/-!
# Global equations for a closed projective family

Homogenize a relation on a single standard affine open. Multiply by
a power of its distinguished coordinate so that the result belongs
to every patch ideal. Noetherianity then gives a finite set of such
relations defining the same quotient rings on all standard opens.
-/

public section
noncomputable section

open Set MvPolynomial
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Embedded

variable {T : Type*} [CommRing T] {d : ℕ} {J : Patches T d}

/-- Homogenization in the coordinate which is one on this patch. -/
@[expose] def homogenizeAt (i : Fin d) (P : MvPolynomial (Fin d) T) : MvPolynomial (Fin d) T :=
  ∑ n ∈ Finset.range (P.totalDegree + 1),
    X i ^ (P.totalDegree - n) * homogeneousComponent n P

theorem homogeneous_homogenizeAt (i : Fin d) (P : MvPolynomial (Fin d) T) :
    (homogenizeAt i P).IsHomogeneous P.totalDegree := by
  refine IsHomogeneous.sum _ _ _ ?_
  intro n hn
  have h := (isHomogeneous_X_pow i (P.totalDegree - n)).mul
    (homogeneousComponent_isHomogeneous n P)
  rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hn))] at h

theorem eval_homogenizeAt {A : Type*} [CommRing A]
    (φ : MvPolynomial (Fin d) T →+* A) {i : Fin d} (hi : φ (X i) = 1)
    (P : MvPolynomial (Fin d) T) :
    φ (homogenizeAt i P) = φ P := by
  simp only [homogenizeAt, map_sum, map_mul, map_pow, hi, one_pow, one_mul]
  rw [← map_sum, sum_homogeneousComponent]

/-- All homogeneous equations whose normalized restrictions are zero
as elements of every affine coordinate ring. -/
@[expose] def equations (J : Patches T d) : Set (MvPolynomial (Fin d) T) :=
  {P | (∃ n, P.IsHomogeneous n) ∧ ∀ j, P ∈ J j}

theorem Compatible.exists_global (h : Compatible J) (i : Fin d)
    {P : MvPolynomial (Fin d) T} (hP : P ∈ J i) :
    ∃ Q ∈ equations J, Q - P ∈ Ideal.span {X i - 1} := by
  classical
  have hnorm : Ideal.Quotient.mk (J i) (X i) = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (J i)), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h.normalized i)
  have hmem : homogenizeAt i P ∈ J i := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [eval_homogenizeAt _ hnorm, Ideal.Quotient.eq_zero_iff_mem]
    exact hP
  choose l hl using h.clear (homogeneous_homogenizeAt i P) hmem
  let r := Finset.univ.sup l
  refine ⟨X i ^ r * homogenizeAt i P,
    ⟨⟨_, (isHomogeneous_X_pow i r).mul (homogeneous_homogenizeAt i P)⟩, ?_⟩, ?_⟩
  · intro j
    have hj : l j ≤ r := Finset.le_sup (Finset.mem_univ _)
    rw [← Nat.sub_add_cancel hj, pow_add, mul_assoc]
    exact (J j).mul_mem_left _ (hl j)
  · let I : Ideal (MvPolynomial (Fin d) T) := Ideal.span {X i - 1}
    have hi : Ideal.Quotient.mk I (X i) = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    change _ ∈ I
    rw [← Ideal.Quotient.eq, map_mul, map_pow, hi, one_pow, one_mul, eval_homogenizeAt _ hi]

/-- Recover the exact patch ideal. This is equality before taking any
radicals or passing to sets of complex points. -/
theorem Compatible.span_eq (h : Compatible J) (i : Fin d) :
    Ideal.span (equations J) ⊔ Ideal.span {X i - 1} = J i := by
  refine le_antisymm (sup_le (Ideal.span_le.mpr fun _ hp => hp.2 i)
    (Ideal.span_le.mpr (singleton_subset_iff.mpr (h.normalized i)))) ?_
  intro P hP
  obtain ⟨Q, hQ, he⟩ := h.exists_global i hP
  have he' : P - Q ∈ Ideal.span ({X i - 1} : Set (MvPolynomial (Fin d) T)) :=
    by simpa only [neg_sub] using (Ideal.span ({X i - 1} : Set (MvPolynomial (Fin d) T))).neg_mem he
  exact Submodule.mem_sup.mpr ⟨Q, Ideal.subset_span hQ, P - Q, he', add_sub_cancel _ _⟩

/-- A finite choice of homogeneous equations preserving all affine
coordinate rings simultaneously. -/
theorem Compatible.exists_equations [IsNoetherianRing T] (h : Compatible J) :
    ∃ (k : ℕ) (Q : Fin k → MvPolynomial (Fin d) T) (D : Fin k → ℕ),
      (∀ j, (Q j).IsHomogeneous (D j)) ∧ patchIdeal Q = J := by
  classical
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial (Fin d) T) (equations J)).mp (IsNoetherian.noetherian _)
  let e := (Fintype.equivFin s).symm
  let Q : Fin (Fintype.card s) → MvPolynomial (Fin d) T := Subtype.val ∘ e
  have hQ : range Q = (s : Set (MvPolynomial (Fin d) T)) := by
    unfold Q
    rw [range_comp, e.range_eq_univ, image_univ]
    exact Subtype.range_coe
  choose D hD using fun j => (hs (show Q j ∈ s from (e j).property)).1
  refine ⟨_, Q, D, hD, funext fun i => ?_⟩
  have he' : Ideal.span (equations J) = Ideal.span (s : Set (MvPolynomial (Fin d) T)) := he
  rw [patchIdeal, hQ, Ideal.span_union, ← he', h.span_eq]

/-- Over the punctured affine curve the Noetherian hypothesis follows
from smoothness of the curve. -/
theorem exists_family {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
    {s : R} {J : Patches (Localization.Away s) d} (h : Compatible J) :
    ∃ (k : ℕ) (F : AlgebraicFamily s d k), patchIdeal F.polynomial = J := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  let : IsNoetherianRing (Localization.Away s) :=
    IsLocalization.isNoetherianRing (Submonoid.powers s) _ inferInstance
  obtain ⟨k, Q, D, hD, he⟩ := h.exists_equations
  exact ⟨k, ⟨Q, D, hD⟩, he⟩

end UniformSkoda.Embedded
