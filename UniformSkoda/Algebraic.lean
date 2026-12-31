module

public import UniformSkoda.Forms.Analytification
public import UniformSkoda.Forms.Original
public import UniformSkoda.Forms.Projective
public import UniformSkoda.Reduction.Connected
public import UniformSkoda.Reduction.RelativeJacobian

/-!
# The estimate for a projective algebraic family

Li, Theorem 1.3. The input is a homogeneous presentation over the
principal open where the parameter is nonzero. Trivializing sections
are algebraic exterior forms on its affine coordinate rings. The
measure is constructed on the embedded family and is concentrated on
the given projective fibre. We subsequently express the same estimate
directly on the projective points.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal

namespace UniformSkoda.Reduction.Projective

/-- The Borel structure of complex projective space. -/
scoped instance instMeasurablePoint (d : ℕ) : MeasurableSpace (Point d) := borel _

scoped instance instBorelPoint (d : ℕ) : BorelSpace (Point d) := ⟨rfl⟩

/-- The Borel structure in a product of a curve chart with projective space. -/
scoped instance instMeasurableBundle (U : Opens ℂ) (d : ℕ) : MeasurableSpace (bundle U d) := borel _

scoped instance instBorelBundle (U : Opens ℂ) (d : ℕ) : BorelSpace (bundle U d) := ⟨rfl⟩

namespace AlgebraicFamily

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k c n : ℕ}
  {F : AlgebraicFamily s d k} (A : CurveChart s)

/-- Projection to the projective coordinates, using exactly the fixed embedding. -/
@[expose] def project (F : AlgebraicFamily s d k) (A : CurveChart s) (x : (F.equations A).zeroLocus) : Point d := point x.val

namespace Trivialization

variable (η : F.Trivialization (n + 1))

/-- The nowhere-zero analytic form obtained by evaluating the algebraic
Kähler differentials in their affine projective coordinates. -/
@[expose] def analyticForm :
    CanonicalForm (bundle A.U d) (F.equations A).zeroLocus parameter (n + 1) :=
  η.toTopForm.canonical A F.homogeneous_numerator

/-- Li (2) on the original embedded family. Only the nonzero fibres in
the parameter chart are used. -/
@[expose] def measure (t : ℂ) : Measure (Point d) :=
  (η.analyticForm A).probability t |>.map (F.project A)

/-- Every algebraic input is on the punctured family. The base chart
is the inverse to a regular parameter, as supplied by
`CurveChart.exists_of_smooth` for a smooth affine curve. -/
theorem estimate (m : ℕ) (hm : 0 < m) (hd : d - c = n + 1) (hs : F.Submersive c)
    (hc : ∀ q, IsConnected (F.fibre q)) :
    (η.analyticForm A).Estimate ((F.equations A).fsFamily m hm) :=
  (F.equations A).estimate m hm _ A.zero hd (F.jacobianCondition A hs)
    (F.eventually_isConnected_fibre A m hm hc)

end Trivialization

end AlgebraicFamily
end UniformSkoda.Reduction.Projective
