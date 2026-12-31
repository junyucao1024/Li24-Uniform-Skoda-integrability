-- Adapted to Lean and Mathlib 4.37.1 for Yang Li, Theorem 1.3.
-- Keep only transport along equal degrees for ordered homogeneous products.
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import StacksCore.Tactic.StacksAttribute

/-! # Transport along equal integer degrees -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w t a m v u

/-! ### Transport along an equality of degrees -/

namespace Stacks

/-- Transport of a term along an equality of integer degrees. -/
def degCast {F : ℤ → Sort*} {i j : ℤ} (h : i = j) (x : F i) : F j := by subst h; exact x

@[simp]
theorem degCast_rfl {F : ℤ → Sort*} {i : ℤ} (x : F i) : degCast (F := F) rfl x = x := rfl

end Stacks

end
