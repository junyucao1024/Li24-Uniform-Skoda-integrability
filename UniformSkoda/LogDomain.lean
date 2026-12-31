module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Logarithmic coordinates in a semistable chart

Li, §§2.1, 2.4–2.6. The local equation is `t = a z₀ … zₚ`.
The independent coordinates are `zⱼ = exp (-ζⱼ)` and the transverse
coordinates are unchanged. Thus `T = -log |t/a|`. The principal angular box
has width `2π`. Its faces have volume zero. All radii refer to unit
polydiscs after fixed coordinate rescalings.
-/

public section

noncomputable section
open Set MeasureTheory

namespace UniformSkoda

/-- Independent logarithmic and transverse coordinates. -/
abbrev LogSpace (p q : ℕ) := (Fin p → ℂ) × (Fin q → ℂ)

/-- Coordinates of the ambient chart, with the dependent coordinate at `none`. -/
abbrev Ambient (p q : ℕ) := (Option (Fin p) → ℂ) × (Fin q → ℂ)

variable {p q : ℕ}

/-- Depths `-log |zᵢ|` in the fibre, including the dependent coordinate. -/
@[expose] def depth (T : ℝ) (r : Fin p → ℝ) : Option (Fin p) → ℝ
  | none => T - ∑ j, r j
  | some j => r j

/-- The independent real coordinates of the logarithms. -/
@[expose] def radial (z : LogSpace p q) : Fin p → ℝ := fun j => (z.1 j).re

/-- Translation vector for a logarithmic scale. -/
@[expose] def shift (q : ℕ) (r : Fin p → ℝ) : LogSpace p q :=
  (fun j => (r j : ℂ), 0)

/-- The full logarithmic tube of a product chart. -/
@[expose] def tube (p q : ℕ) (T : ℝ) : Set (LogSpace p q) :=
  {z | (∀ i, 0 < depth T (radial z) i) ∧ ‖z.2‖ < 1}

/-- A fixed compact box with one full period in every angular coordinate. -/
@[expose] def logBox (p q : ℕ) : Set (LogSpace p q) :=
  {z | (∀ j, |(z.1 j).re| ≤ 1 ∧ |(z.1 j).im| ≤ Real.pi) ∧ ‖z.2‖ ≤ 1/4}

/-- The principal lift of the inner chart. The margin also controls the
dependent coordinate when all the other radii vary at once. -/
@[expose] def innerBox (p q : ℕ) (T : ℝ) : Set (LogSpace p q) :=
  {z | (∀ i, (p : ℝ) + 4 ≤ depth T (radial z) i) ∧
    (∀ j, |(z.1 j).im| ≤ Real.pi) ∧ ‖z.2‖ ≤ 1/4}

/-- The monomial in Li (4) in these coordinates, for arbitrary real orders. -/
@[expose] def logWeight (T : ℝ) (a : Option (Fin p) → ℝ) (z : LogSpace p q) : ENNReal :=
  ENNReal.ofReal (Real.exp (-(∑ i, 2 * a i * depth T (radial z) i)))

end UniformSkoda
