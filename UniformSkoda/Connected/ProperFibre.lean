module

public import UniformSkoda.Connected.Projection
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

/-!
# Separating one complex point in a finite fibre

For a finite algebra over polynomial coordinates, the points over a
given tuple form a finite set of algebra homomorphisms over that base.
A finite product of regular functions separates one point from the
rest of the fibre.
-/

public section
noncomputable section

open Set
open UniformSkoda.Reduction

namespace UniformSkoda.Connected

variable {ι A : Type} [CommRing A] [Algebra ℂ A] [Algebra (MvPolynomial ι ℂ) A]
    [IsScalarTower ℂ (MvPolynomial ι ℂ) A] [Module.Finite (MvPolynomial ι ℂ) A]

/-- The fibre is finite, even if the algebra has nilpotents. -/
theorem finite_project_fibre (x : ι → ℂ) :
    {p : ComplexPoint A | project ι p = x}.Finite := by
  let := (MvPolynomial.eval x).toAlgebra
  let f : {p : ComplexPoint A // project ι p = x} → (A →ₐ[MvPolynomial ι ℂ] ℂ) :=
    fun p =>
      { toRingHom := p.val.toRingHom
        commutes' := fun r => by
          change p.val (algebraMap (MvPolynomial ι ℂ) A r) = MvPolynomial.eval x r
          rw [← eval_project p.val r, p.property] }
  apply finite_coe_iff.mp
  apply Finite.of_injective f
  intro p q h
  exact Subtype.ext (AlgHom.ext fun a => DFunLike.congr_fun h a)

/-- One regular function separates a chosen point from every other
point over the same base coordinate. -/
theorem exists_separating_element (p : ComplexPoint A) :
    ∃ u : A, ∀ q : ComplexPoint A, project ι q = project ι p → q u = p u → q = p := by
  classical
  let F := {q : ComplexPoint A | project ι q = project ι p ∧ q ≠ p}
  have hF : F.Finite := (finite_project_fibre (A := A) (project ι p)).subset fun _ h => h.1
  let := hF.fintype
  have ha (q : F) : ∃ a : A, p a ≠ q.val a := by
    by_contra! h
    exact q.property.2 (AlgHom.ext h).symm
  choose a h using ha
  let b (q : F) := a q - algebraMap ℂ A (q.val (a q))
  have hn : p (∏ q : F, b q) ≠ 0 := by
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro q _
    dsimp only [b]
    rw [map_sub, p.commutes, sub_ne_zero]
    exact h q
  refine ⟨∏ q : F, b q, fun q hq he => ?_⟩
  by_contra hne
  apply hn
  rw [← he, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (⟨q, hq, hne⟩ : F))
  simp [b]

end UniformSkoda.Connected
