module

public import UniformSkoda.Connected.PrimitiveLift
import Mathlib.RingTheory.Localization.Finiteness

/-!
# A generically separating regular function

In the connectedness comparison for Li §1, after a finite projection to
affine space we want a single equation. A primitive element of the generic
fibre can be chosen in the original ring. Finite generation then gives a
single nonzero denominator on the base, outside whose zero set the new
coordinate separates all points in every fibre.
-/

public section
noncomputable section

open Polynomial UniformSkoda.Reduction
open scoped nonZeroDivisors

namespace UniformSkoda.Connected

section Algebra

variable (R A : Type) [CommRing R] [IsDomain R] [CharZero R] [CommRing A] [IsDomain A]
    [Algebra R A] [FaithfulSMul R A] [Module.Finite R A]

omit [IsDomain A] [FaithfulSMul R A] in
private theorem primitive_relations_generic
    (K L : Type) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra R L] [Algebra A L] [Algebra K L]
    [IsScalarTower R K L] [IsScalarTower R A L]
    [IsLocalization (Algebra.algebraMapSubmonoid A R⁰) L]
    (hM : Algebra.algebraMapSubmonoid A R⁰ ≤ A⁰) :
    ∃ u : A, ∀ a : A, ∃ d : R, d ≠ 0 ∧ ∃ P : R[X], aeval u P = d • a := by
  have : Module.Finite K L := Module.Finite.of_isLocalization R A R⁰
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  let pb := Field.powerBasisOfFiniteOfSeparable K L
  obtain ⟨⟨u, _, r, hr, rfl⟩, hu⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid A R⁰) pb.gen
  change pb.gen * algebraMap A L (algebraMap R A r) = algebraMap A L u at hu
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K L] at hu
  have hr' : algebraMap R K r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hr)
  have hgen : Algebra.adjoin K {algebraMap A L u} = ⊤ := by
    apply top_unique
    rw [← pb.adjoin_gen_eq_top]
    apply Algebra.adjoin_singleton_le
    have he : pb.gen = (algebraMap R K r)⁻¹ • algebraMap A L u := by
      rw [← hu, mul_comm, ← Algebra.smul_def, inv_smul_smul₀ hr']
    rw [he]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at hgen
  refine ⟨u, fun a => ?_⟩
  obtain ⟨P, hP⟩ := hgen (algebraMap A L a)
  obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec R⁰ P
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd,
    IsLocalization.integerNormalization R⁰ P, ?_⟩
  apply IsLocalization.injective L hM
  have hcomm : (algebraMap K L).comp (algebraMap R K) =
      (algebraMap A L).comp (algebraMap R A) := by
    rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  rw [map_aeval_eq_aeval_map hcomm, he]
  change ((aeval (algebraMap A L u)).restrictScalars R) (d • P) = _
  rw [map_smul]
  change d • aeval (algebraMap A L u) P = _
  rw [hP]
  exact (map_smul (IsScalarTower.toAlgHom R A L) d a).symm

/-- A primitive coordinate with coefficients in the base after clearing denominators
for each element separately. -/
theorem primitive_relations :
    ∃ u : A, ∀ a : A, ∃ d : R, d ≠ 0 ∧ ∃ P : R[X], aeval u P = d • a := by
  let K := FractionRing R
  let M := Algebra.algebraMapSubmonoid A R⁰
  let L := Localization M
  have hM : M ≤ A⁰ := by
    rintro _ ⟨r, hr, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero,
      map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)]
    exact mem_nonZeroDivisors_iff_ne_zero.mp hr
  have : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L hM
  have : Module.Finite K L := Module.Finite.of_isLocalization R A R⁰
  let _ : Field L := (isField_of_isIntegral_of_isField' (S := L) (Field.toIsField K)).toField
  exact primitive_relations_generic R A K L hM

/-- One denominator works for the entire finite algebra. -/
theorem primitive_common_denominator :
    ∃ (u : A) (D : R), D ≠ 0 ∧ ∀ a : A, ∃ P : R[X], aeval u P = D • a := by
  obtain ⟨u, hu⟩ := primitive_relations R A
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := A)
  choose d hd P hP using fun i => hu (s i)
  let D := ∏ i, d i
  refine ⟨u, D, Finset.prod_ne_zero_iff.mpr (fun i _ => hd i), ?_⟩
  intro a
  have ha : a ∈ Submodule.span R (Set.range s) := by rw [hs]; trivial
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨e, he⟩ : d i ∣ D := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    exact ⟨e • P i, by rw [map_smul, hP, he, mul_comm, mul_smul]⟩
  | zero => exact ⟨0, by rw [map_zero, smul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q, hQ⟩ := hx
    obtain ⟨W, hW⟩ := hy
    exact ⟨Q + W, by rw [map_add, hQ, hW, smul_add]⟩
  | smul r x _ hx =>
    obtain ⟨Q, hQ⟩ := hx
    exact ⟨r • Q, by rw [map_smul, hQ, smul_comm]⟩

end Algebra

/-- A single coordinate separates points of every fibre outside a proper
hypersurface of the base. -/
theorem primitive_projection (ι A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A]
    [Algebra (MvPolynomial ι ℂ) A] [IsScalarTower ℂ (MvPolynomial ι ℂ) A]
    [FaithfulSMul (MvPolynomial ι ℂ) A] [Module.Finite (MvPolynomial ι ℂ) A] :
    ∃ (u : A) (D : MvPolynomial ι ℂ), D ≠ 0 ∧ ∀ p q : ComplexPoint A,
      MvPolynomial.eval (project ι p) D ≠ 0 → project ι p = project ι q → p u = q u → p = q := by
  obtain ⟨u, D, hD, h⟩ := primitive_common_denominator (MvPolynomial ι ℂ) A
  refine ⟨u, D, hD, fun p q hp hx hu => AlgHom.ext fun a => mul_left_cancel₀ hp ?_⟩
  obtain ⟨P, hP⟩ := h a
  calc
    _ = (specialize P (project ι p)).eval (p u) := by
      rw [specialize_eval, hP, Algebra.smul_def, map_mul, eval_project]
    _ = _ := by rw [hx, hu, specialize_eval, hP, Algebra.smul_def, map_mul, eval_project]

end UniformSkoda.Connected
