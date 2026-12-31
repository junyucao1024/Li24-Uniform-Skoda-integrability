module

public import UniformSkoda.Examples.PointFamily

/-!
# A degeneration of plane cubics over the punctured affine line

The equation is x³ + y³ = Tz³. The central cubic of this presentation
has three concurrent lines, so its crossing is not simple normal. On the
punctured base we use the same parameter, chart and base ring as for the
point example. The fibres here have positive dimension.
-/

public section
noncomputable section

open MvPolynomial
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Cubic

/-- Coordinate ring of the punctured base. -/
abbrev Base := Point.Base

/-- Image of T in the punctured base ring. -/
@[expose] def T : Base := algebraMap (Polynomial ℂ) Base Point.parameter

theorem isUnit_T : IsUnit T :=
  IsLocalization.Away.algebraMap_isUnit Point.parameter

/-- Homogeneous cubic with variable third coefficient. -/
@[expose] def equation : MvPolynomial (Fin 3) Base :=
  X 0 ^ 3 + X 1 ^ 3 - C T * X 2 ^ 3

theorem homogeneous : equation.IsHomogeneous 3 :=
  ((isHomogeneous_X_pow 0 3).add (isHomogeneous_X_pow 1 3)).sub
    (isHomogeneous_C_mul_X_pow T 2 3)

/-- The family of projective plane curves, given by one equation. -/
@[expose] def family : AlgebraicFamily Point.parameter 3 1 where
  polynomial _ := equation
  degree _ := 3
  homogeneous _ := homogeneous

/-- Normalized affine patch with coordinate i equal to 1. -/
abbrev Patch (i : Fin 3) := patchRing family.polynomial i

/-- The three homogeneous coordinates restricted to the normalized patch. -/
@[expose] def coord (i j : Fin 3) : Patch i := patchMap family.polynomial i (X j)

@[simp] theorem coord_self (i : Fin 3) : coord i i = 1 := patchMap_X _ _

theorem coord_equation (i : Fin 3) :
    coord i 0 ^ 3 + coord i 1 ^ 3 = algebraMap Base (Patch i) T * coord i 2 ^ 3 := by
  have h : patchMap family.polynomial i equation = 0 :=
    patchMap_eq_zero family.polynomial i 0
  rw [equation, map_sub, sub_eq_zero, map_add, map_mul, map_pow, map_pow, map_pow] at h
  exact h

end UniformSkoda.Examples.Cubic
