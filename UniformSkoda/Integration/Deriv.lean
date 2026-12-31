module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Basic

/-!
# Complex coordinate derivatives in the trace calculation

Li §2.3, Proposition 2.4. We use twice the Wirtinger derivatives,
so the diagonal mixed derivative equals the real Laplacian of the
corresponding complex line. The Hermitian matrix of a local potential
uses one quarter of this mixed derivative.
-/

public section
noncomputable section

namespace UniformSkoda.Integration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate vector in direction `i`. -/
@[expose] def axis (i : ι) : ι → ℂ := Pi.single i 1

/-- Twice the holomorphic Wirtinger derivative. -/
@[expose] def dz (i : ι) (f : (ι → ℂ) → ℂ) (x : ι → ℂ) : ℂ :=
  fderiv ℝ f x (axis i) - Complex.I * fderiv ℝ f x (Complex.I • axis i)

/-- Twice the antiholomorphic Wirtinger derivative. -/
@[expose] def dzbar (i : ι) (f : (ι → ℂ) → ℂ) (x : ι → ℂ) : ℂ :=
  fderiv ℝ f x (axis i) + Complex.I * fderiv ℝ f x (Complex.I • axis i)

/-- Four times the mixed derivative of a local potential. -/
@[expose] def dd (i j : ι) (f : (ι → ℂ) → ℂ) (x : ι → ℂ) : ℂ :=
  dz i (dzbar j f) x

end UniformSkoda.Integration
