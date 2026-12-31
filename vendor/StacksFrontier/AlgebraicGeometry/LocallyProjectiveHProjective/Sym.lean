-- Adapted to Lean and Mathlib 4.37.1 for Yang Li, Theorem 1.3.
-- Keep the degree-zero and degree-one results, omitting the H-projective comparison.
module

public import StacksFrontier.AlgebraicGeometry.CoherentFinite.Basic
public import StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.AffineChartSections
public import StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.GeneratedInDegreeOne

/-! # Finiteness in degrees zero and one for the sheaf symmetric algebra -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PresheafOfModules
open Stacks.SymGraded
open Stacks.AlgebraicGeometry.RelativeProjBridge

universe u

namespace Stacks.LocallyProjectiveHProjective

/-! ### The algebraic input -/

section Algebra

variable {R : Type u} [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- **The degree-zero piece of a symmetric algebra is the multiples of the unit.** -/
theorem exists_smul_oneG (t : gradedPiece (R := R) M 0) : ∃ r : R, r • oneG M = t := by
  have h0 : (t : SymmetricAlgebra R M) ∈ (1 : Submodule R (SymmetricAlgebra R M)) := by
    rw [← gradedPiece_zero (R := R) (M := M)]
    exact t.property
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp h0
  exact ⟨r, Subtype.ext ((Algebra.algebraMap_eq_smul_one r).symm.trans hr)⟩

/-- **The degree-one piece of a symmetric algebra is spanned by the images of a generating
family of the module.** -/
theorem exists_sum_smul_ιG {k : ℕ} (g : Fin k → M) (hg : Submodule.span R (Set.range g) = ⊤)
    (t : gradedPiece (R := R) M 1) : ∃ c : Fin k → R, t = ∑ j, c j • ιG M (g j) := by
  have hmem : (t : SymmetricAlgebra R M) ∈ LinearMap.range (SymmetricAlgebra.ι R M) := by
    have h : (t : SymmetricAlgebra R M) ∈ SymPow.symmetricPower 1 R M := t.property
    rwa [SymPow.symmetricPower, pow_one] at h
  obtain ⟨m, hm⟩ := hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (show m ∈ Submodule.span R (Set.range g) from hg ▸ Submodule.mem_top)
  refine ⟨c, ?_⟩
  rw [show t = ιG (R := R) M m from Subtype.ext hm.symm, ← hc]
  simp

end Algebra

/-! ### The sheaf-level consequences -/

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent]
  (hqc : IsQuasicoherentPieces E) {V : X.Opens} (hV : IsAffineOpen V)

include hV in
/-- **Every degree-zero section of `Sym(E)` over an affine open is a multiple of the unit.** -/
theorem exists_smul_one_eq (z : (schemeSheafGradedAlgebra E hqc).sectionPieces V 0) :
    ∃ r : ↥Γ(X, V), r • (schemeSheafGradedAlgebra E hqc).one V = z := by
  obtain ⟨t, ht⟩ := (bijective_sheafifyUnit_app_of_isAffineOpen E hV 0).2 z
  obtain ⟨r, hr⟩ := exists_smul_oneG (R := ↥Γ(X, V)) ↥Γ(E, V) t
  exact ⟨r, ((map_smul _ r (oneG (R := ↥Γ(X, V)) ↥Γ(E, V))).symm.trans
    (congrArg _ hr)).trans ht⟩

include hV in
/-- **The degree-one sections of `Sym(E)` over an affine open are spanned by finitely many of
them**, for `E` quasi-coherent of finite type: the sections of `E` over the open are a finite
module by [Stacks, Tag 01PB], and the degree-one piece of the symmetric algebra of a module is
the image of the module. -/
theorem exists_fin_span_piece_one [E.IsFiniteType] :
    ∃ (k : ℕ) (u : Fin k → (schemeSheafGradedAlgebra E hqc).sectionPieces V 1),
      ∀ w : (schemeSheafGradedAlgebra E hqc).sectionPieces V 1,
        ∃ c : Fin k → ↥Γ(X, V), w = ∑ j, c j • u j := by
  have hfin : Module.Finite ↥Γ(X, V) ↥Γ(E, V) :=
    Stacks.AlgebraicGeometry.CoherentFinite.finite_sections E hV
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := ↥Γ(X, V)) (M := ↥Γ(E, V))
  let F : gradedPiece (R := ↥Γ(X, V)) ↥Γ(E, V) 1 →ₗ[↥Γ(X, V)]
      (schemeSheafGradedAlgebra E hqc).sectionPieces V 1 :=
    (Hom.app (sheafifyUnit (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
      (siteGradedPiece E.val 1)) (op V)).hom
  refine ⟨k, fun j => F (ιG (R := ↥Γ(X, V)) ↥Γ(E, V) (g j)), fun w => ?_⟩
  obtain ⟨t, ht⟩ := (bijective_sheafifyUnit_app_of_isAffineOpen E hV 1).2 w
  obtain ⟨c, hc⟩ := exists_sum_smul_ιG (R := ↥Γ(X, V)) ↥Γ(E, V) g hg t
  refine ⟨c, ?_⟩
  have hFt : F t = w := ht
  rw [← hFt, hc, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul F (c j) _

/-! ### The hypotheses of the chart statement, for the symmetric algebra -/

include hV in
/-- **The degree-zero part of the ring of sections of `Sym(E)` over an affine open is the image
of the structure map.** -/
theorem exists_strHom_eq (z : (schemeSheafGradedAlgebra E hqc).sectionRing V)
    (hz : z ∈ (schemeSheafGradedAlgebra E hqc).grading V 0) :
    ∃ r : ↥Γ(X, V), (schemeSheafGradedAlgebra E hqc).strHom V r = z := by
  obtain ⟨w, hw⟩ := ((schemeSheafGradedAlgebra E hqc).mem_grading_iff V z).mp hz
  obtain ⟨r, hr⟩ := exists_smul_one_eq E hqc hV w
  refine ⟨r, ?_⟩
  rw [(schemeSheafGradedAlgebra E hqc).strHom_apply V r, hr]
  exact hw

include hV in
/-- **The degree-one part of the ring of sections of `Sym(E)` over an affine open is generated,
as a module over the functions on that open, by finitely many elements.** -/
theorem exists_fin_span_grading_one [E.IsFiniteType] :
    ∃ (k : ℕ) (y : Fin (k + 1) → (schemeSheafGradedAlgebra E hqc).sectionRing V),
      (∀ j, y j ∈ (schemeSheafGradedAlgebra E hqc).grading V 1) ∧
        ∀ z ∈ (schemeSheafGradedAlgebra E hqc).grading V 1,
          ∃ c : Fin (k + 1) → ↥Γ(X, V),
            z = ∑ j, (schemeSheafGradedAlgebra E hqc).strHom V (c j) * y j := by
  obtain ⟨k, u, hu⟩ := exists_fin_span_piece_one E hqc hV
  refine ⟨k, Fin.cons 0 fun j => DirectSum.of _ 1 (u j), ?_, ?_⟩
  · refine Fin.cases ?_ ?_
    · rw [Fin.cons_zero]
      exact AddSubgroup.zero_mem _
    · intro j
      rw [Fin.cons_succ]
      exact (schemeSheafGradedAlgebra E hqc).of_mem_grading V (u j)
  · intro z hz
    obtain ⟨w, hw⟩ := ((schemeSheafGradedAlgebra E hqc).mem_grading_iff V z).mp hz
    obtain ⟨c, hc⟩ := hu w
    refine ⟨Fin.cons 0 c, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_zero, map_zero, zero_mul, zero_add, ← hw, hc,
      map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.cons_succ, Fin.cons_succ]
    exact ((schemeSheafGradedAlgebra E hqc).strHom_mul_of V (c j) (u j)).symm

end Stacks.LocallyProjectiveHProjective

end
