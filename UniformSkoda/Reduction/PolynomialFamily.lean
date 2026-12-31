module

public import UniformSkoda.Reduction.ProjectiveFamily
public import UniformSkoda.Reduction.Curve
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.TypeStar

/-!
# Projective families given by algebraic equations

Evaluating homogeneous polynomials with regular coefficients along the
analytic chart of an affine curve gives holomorphic equations on the
product with projective space.

The coefficients of the original family may instead be regular on a
principal punctured neighbourhood. We clear the denominators in each
equation, preserving its homogeneous degree. No assertion about the
zero set of the cleared equations over the missing point is needed.
-/

public section
noncomputable section

open Set TopologicalSpace MvPolynomial
open scoped Topology ContDiff

namespace UniformSkoda.Reduction

variable {R : Type*} [CommRing R] [Algebra ℂ R] {d k : ℕ}

namespace ComplexPoint

/-- Pulling back a polynomial along a homomorphism of coefficient rings
commutes with evaluation on complex points. -/
theorem polynomialPoint_map {S : Type*} [CommRing S] [Algebra ℂ S]
    [Algebra R S] [IsScalarTower ℂ R S] (q : ComplexPoint S) {ι : Type*}
    (w : ι → ℂ) (P : MvPolynomial ι R) :
    polynomialPoint q w (MvPolynomial.map (algebraMap R S) P) =
      polynomialPoint (restrict R q) w P := by
  rw [polynomialPoint_eval, polynomialPoint_eval, MvPolynomial.eval₂_map]
  rfl

omit [Algebra ℂ R] in
/-- A homogeneous polynomial on an affine open has a homogeneous
numerator of the same degree. This holds even when the localization map
is not injective. -/
theorem exists_homogeneous_numerator {ι : Type*} (s : R)
    (P : MvPolynomial ι (Localization.Away s)) {b : ℕ} (hP : P.IsHomogeneous b) :
    ∃ (Q : MvPolynomial ι R) (n : ℕ), Q.IsHomogeneous b ∧
      MvPolynomial.map (algebraMap R (Localization.Away s)) Q =
        P * C (algebraMap R (Localization.Away s) s ^ n) := by
  let := MvPolynomial.algebraMvPolynomial (σ := ι) (R := R) (S := Localization.Away s)
  obtain ⟨⟨Q, ⟨r, hr⟩⟩, hQ⟩ :=
    IsLocalization.surj ((Submonoid.powers s).map (C (σ := ι))) P
  obtain ⟨_, ⟨n, rfl⟩, rfl⟩ := hr
  simp only [MvPolynomial.algebraMap_def, MvPolynomial.map_C, map_pow] at hQ
  refine ⟨homogeneousComponent b Q, n,
    (mem_homogeneousSubmodule b _).mp (homogeneousComponent_mem b Q), ?_⟩
  calc
    _ = homogeneousComponent b (MvPolynomial.map (algebraMap R (Localization.Away s)) Q) := by
      ext m
      rw [coeff_map, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_map]
      split <;> simp
    _ = _ := by
      rw [← hQ, ← map_pow]
      apply homogeneousComponent_eq_self
      exact hP.mul (isHomogeneous_C ι (algebraMap R (Localization.Away s) s ^ n))

end ComplexPoint

namespace Projective.Equations

variable {U : Opens ℂ}

/-- Homogeneous polynomial equations evaluated in any analytic base chart. -/
@[expose] def ofPolynomials (a : ℂ → ComplexPoint R)
    (ha : ∀ z ∈ U, ComplexPoint.HolomorphicAt a z)
    (P : Fin k → MvPolynomial (Fin d) R) {b : Fin k → ℕ}
    (hb : ∀ j, (P j).IsHomogeneous (b j)) : Equations U d k where
  polynomial j x := ComplexPoint.polynomialPoint (a x.1) x.2 (P j)
  degree := b
  homogeneous j t _ w s := by
    have h := (hb j).eval₂_smul (a t).toRingHom (algebraMap ℂ R s) w
    rw [map_pow, show (a t).toRingHom (algebraMap ℂ R s) = s from (a t).commutes s] at h
    simp only [ComplexPoint.polynomialPoint_eval]
    exact h
  holomorphic j z hz := by
    have h : ComplexPoint.HolomorphicAt (fun w : ℂ × Vec d => a w.1) z := fun r =>
      (ha z.1 hz r).comp_of_eq (analyticAt_fst (p := z)) rfl
    have h' := h.polynomialPoint (v := fun w => w.2)
      (fun i => (ComplexPoint.analyticAt_proj i z.2).comp_of_eq (analyticAt_snd (p := z)) rfl)
    exact (h' (P j)).contDiffAt.contDiffWithinAt

/-- After clearing the denominators the equations extend holomorphically
across the centre. On the original principal open each equation differs
from its original value by a power of the input denominator. -/
theorem exists_equations_of_away (a : ℂ → ComplexPoint R)
    (ha : ∀ z ∈ U, ComplexPoint.HolomorphicAt a z) (s : R)
    (P : Fin k → MvPolynomial (Fin d) (Localization.Away s))
    {b : Fin k → ℕ} (hb : ∀ j, (P j).IsHomogeneous (b j)) :
    ∃ (D : Equations U d k) (n : Fin k → ℕ), D.degree = b ∧
      ∀ z, ∀ q : ComplexPoint (Localization.Away s), ComplexPoint.restrict R q = a z →
        ∀ j w, D.polynomial j (z, w) =
          a z s ^ n j * ComplexPoint.polynomialPoint q w (P j) := by
  choose Q n hQ he using fun j => ComplexPoint.exists_homogeneous_numerator s (P j) (hb j)
  refine ⟨ofPolynomials a ha Q hQ, n, rfl, ?_⟩
  intro z q hq j w
  change ComplexPoint.polynomialPoint (a z) w (Q j) = _
  rw [← hq, ← ComplexPoint.polynomialPoint_map, he j, map_mul,
    ComplexPoint.polynomialPoint_C, map_pow, mul_comm]
  rfl

end Projective.Equations

end UniformSkoda.Reduction
