-- Adapted to Lean and Mathlib 4.37.1 for Yang Li, Theorem 1.3.
-- Keep only the definition of generation in degree one on the site.
module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedAlgebraBridge

/-! # Generation in degree one for sheaves of graded algebras -/

@[expose] public noncomputable section

open CategoryTheory

universe t a v u

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- **The algebra is generated in degree one over an object of the site.** Every additive subgroup
of the degree-`1 + n` local sections which contains every product of a degree-one local section
with a degree-`n` one is the whole group.

For the symmetric algebra of a sheaf of modules this is the sheaf-level form of the statement that
`Symⁿ⁺¹` is spanned by the products of a generator with `Symⁿ`. -/
def IsGeneratedInDegreeOne (A : GradedAlgebra.{t, a} R) (W : Cᵒᵖ) : Prop :=
  ∀ (n : ℕ) (P : AddSubgroup ((A.piece (1 + (n : ℤ))).val.obj W)),
    (∀ (x : (A.piece 1).val.obj W) (y : (A.piece (n : ℤ)).val.obj W),
      (A.mul 1 n).app W x y ∈ P) → P = ⊤

end SheafOfModules.GradedAlgebra

end
