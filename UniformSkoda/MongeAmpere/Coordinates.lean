module

public import UniformSkoda.MongeAmpere.Weight
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Li 1.4 in local coordinates

The public formulation only needs Mathlib. In particular, the equation
can be tested on an arbitrary cover by charts, without supplying a
preferred manifold structure or using any global Kähler definitions.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere


variable {d n : ℕ} {M : Type*} [TopologicalSpace M]
  {j : M → Point d} {e e' : OpenPartialHomeomorph M (Space n)} {u : M → ℝ}
  {U : Set M} {x : M}

/-- The Hermitian matrix of complex second derivatives in ordinary
real coordinates. The two directions for each coordinate are 1 and i. -/
@[expose] def hessian {n : ℕ} (f : Space n → ℝ) (z : Space n) :
    Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k =>
  let B := fderiv ℝ (fderiv ℝ f) z
  let a := EuclideanSpace.single j (1 : ℂ)
  let b := EuclideanSpace.single k (1 : ℂ)
  ((B a b : ℂ) + B (Complex.I • a) (Complex.I • b) +
    Complex.I * (B a (Complex.I • b) - B (Complex.I • a) b)) / 4

/-- Smooth strict plurisubharmonicity of a local potential. -/
@[expose] def PositiveIn (e : OpenPartialHomeomorph M (Space n)) (U : Set M) (u : M → ℝ) : Prop :=
  ∀ y ∈ U, ContDiffAt ℝ ∞ (u ∘ e.symm) (e y) ∧ (hessian (u ∘ e.symm) (e y)).PosDef

variable [MeasurableSpace M]

/-- Named instances keep the individual chart formulas identical
when the definitions are elaborated in a single standalone file. -/
theorem two : Nat.AtLeastTwo 2 := inferInstance
theorem scalars : IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞ := inferInstance
theorem modelBorel (n : ℕ) : BorelSpace (Space n) := inferInstance
attribute [local instance 2200] two scalars modelBorel
attribute [-instance] IsScalarTower.right

/-- The coordinate volume identity on an open subset of a chart. -/
@[expose] def EquationIn (e : OpenPartialHomeomorph M (Space n)) (U : Set M)
    (u : M → ℝ) (ν : Measure M) : Prop :=
  ∀ S : Set M, MeasurableSet S → S ⊆ U →
    ν S = ∫⁻ z in e '' S, ENNReal.ofReal (2 ^ n * (hessian (u ∘ e.symm) z).det.re)

/-- The normalized equation on the fibre. There is just one total
volume factor, common to every patch, chart and Borel set. -/
@[expose] def Equation (n : ℕ) (j : M → Point d) (m : ℕ) (t : ℂ)
    (μ : Measure M) (φ : M → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsGreatest (range φ) 0 ∧
  ∃ V : ℝ≥0∞, 0 < V ∧ V < ⊤ ∧ ∀ x : M,
    ∃ (e : OpenPartialHomeomorph M (Space n)) (i : Fin d) (U : Set M),
      Adapted j e ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧ MapsTo j U (patch i) ∧
      PositiveIn e U (φ + weight j m t i) ∧ EquationIn e U (φ + weight j m t i) (V • μ)

theorem hessian_eq {f : Space n → ℝ} {z : Space n} (hf : ContDiffAt ℝ 2 f z) :
    hessian f z = complexHessian f z := by
  ext j k : 2
  exact (complexHessian_apply hf j k).symm

end UniformSkoda.MongeAmpere
