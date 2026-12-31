module

public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Uniform Skoda integrability and Calabi–Yau degeneration
Yang Li, Analysis & PDE 17 (2024), 2247–2256, Theorems 1.1, 1.3, 1.4, 2.9 and 3.1.
Skoda tests admit extended real values. The equation in §3.3 uses
smooth Kähler potentials. Volumes in independent
complex coordinates are Cartesian Lebesgue measures. The fixed dimensional
factor in the positive volume of a holomorphic form cancels in (2).
The only missing terms in this file are the proofs of the named theorems.
-/
public section
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace CStarAlgebra.toNormedRing
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2500] Real.normedCommRing
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology
namespace Skoda
/-- The nonnegative extended weight exp(−αt), infinite at a pole for positive α. -/
@[expose] def exponentialWeight (α : ℝ) (t : EReal) : ℝ≥0∞ :=
  EReal.exp ((-α : ℝ) * t)
end Skoda
namespace UniformSkoda

/-! ## Semistable charts and formula (4)
The first block of independent coordinates ranges over punctured discs,
the second over ordinary discs. The missing coordinate has index `none`.
-/
/-- Independent graph variables, first logarithmic and then transverse. -/
abbrev LogSpace (p q : ℕ) := (Fin p → ℂ) × (Fin q → ℂ)
/-- One dependent coordinate, p further branch coordinates and q transverse coordinates. -/
abbrev Ambient (p q : ℕ) := (Option (Fin p) → ℂ) × (Fin q → ℂ)
/-- Positive logarithmic length on the punctured unit disc. -/
@[expose] def logLength (t : ℂ) : ℝ := -Real.log ‖t‖
section
variable {p q : ℕ}
/-- Solve the product equation for the coordinate indexed by none. -/
@[expose] def cartesianFibre (s : ℂ) (z : LogSpace p q) : Ambient p q :=
  (fun i => match i with
    | none => s / ∏ j, z.1 j
    | some j => z.1 j, z.2)
/-- Product of the squared radial weights, including the dependent coordinate. -/
@[expose] def independentWeight (s : ℂ) (a : Option (Fin p) → ℝ)
    (z : LogSpace p q) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, ‖(cartesianFibre s z).1 i‖ ^ (2 * a i))
/-- Density of logarithmic volume relative to Cartesian Lebesgue measure. -/
@[expose] def polarDensity (z : LogSpace p q) : ℝ≥0∞ :=
  ∏ j, (ENNReal.ofReal ‖z.1 j‖ ^ 2)⁻¹
end
/-- Circle submeans in deficit form, including discs on which the
potential can be identically negative infinity. -/
@[expose] def CircleSubmeanOn (φ : ℂ → EReal) (U : Set ℂ) : Prop :=
  ∀ c : ℂ, ∀ r : ℝ, 0 < r → closedBall c r ⊆ U →
    ∀ C : ℝ, (∀ z ∈ closedBall c r, φ z ≤ (C : EReal)) →
      (∫⁻ θ in Ioc 0 (↑(2 : ℕ) * Real.pi), ((C : EReal) - φ (circleMap c r θ)).toENNReal) ≤
        ENNReal.ofReal (↑(2 : ℕ) * Real.pi) * ((C : EReal) - φ c).toENNReal
namespace Snc
open IsManifold
open scoped Manifold ContDiff
/-- A domain and a continuous local potential for the fixed background. -/
structure Frame (X : Type*) [TopologicalSpace X] where
  domain : Set X
  isOpen : IsOpen domain
  pot : X → ℝ
  continuous : ContinuousOn pot domain
section
variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {d : ℕ}
/-- At a central point the equation is a nonvanishing unit times
a product of distinct coordinates. The local branches have global labels. -/
@[expose] def SimpleAt (ψ : E ≃L[ℂ] (Fin d → ℂ)) (π : X → ℂ) (D : I → Set X) (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X E, e ∈ maximalAtlas 𝓘(ℂ, E) ω X ∧ x ∈ e.source ∧
    ∃ (J : Finset (Fin d)) (label : J ↪ I) (u : X → ℂ),
      (∀ j : J, ψ (e x) j = 0) ∧ ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω u x ∧ u x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, π y = u y * ∏ j : J, ψ (e y) j ∧
        ∀ i, y ∈ D i ↔ ∃ j : J, label j = i ∧ ψ (e y) j = 0
/-- Proper germ with connected nearby fibres and labelled simple central divisor. -/
structure Family (E X I : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (d : ℕ) where
  ψ : E ≃L[ℂ] (Fin d → ℂ)
  π : X → ℂ
  continuous : Continuous π
  proper : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (π ⁻¹' closedBall 0 ρ)
  connected : ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsPreconnected (π ⁻¹' {t})
  component : I → Set X
  nonempty : ∀ i, (component i).Nonempty
  vertical : ∀ i, component i ⊆ π ⁻¹' {0}
  simple : ∀ x, π x = 0 → SimpleAt ψ π component x
  frames : Set (Frame X)
  covered : ∀ x, π x = 0 → ∃ V ∈ frames, x ∈ V.domain
namespace Family
variable (S : Family E X I d)
/-- The level set at the specified base value. -/
@[expose] def fibre (t : ℂ) : Set X := S.π ⁻¹' {t}
/-- Maximum number of independent zero-weight directions on a nonempty intersection. -/
@[expose] def exponent [Fintype I] (a : I → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun J : Finset I =>
    J.Nonempty ∧ (∃ x, ∀ i ∈ J, x ∈ S.component i) ∧ ∀ i ∈ J, a i = 0).sup
      fun J => J.card - 1
/-- Biholomorphic chart with a constant times a product as base parameter. -/
structure Polydisc where
  p : ℕ
  q : ℕ
  dim : p + q + 1 = d
  map : OpenPartialHomeomorph (Ambient p q) X
  source : closedBall 0 1 ⊆ map.source
  analytic : ∀ z ∈ closedBall 0 1, ContMDiffAt 𝓘(ℂ, Ambient p q) 𝓘(ℂ, E) ω map z
  inverse : ∀ z ∈ closedBall 0 1, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient p q) ω map.symm (map z)
  a : ℂ
  a_ne : a ≠ 0
  equation : ∀ z ∈ closedBall 0 1, S.π (map z) = a * ∏ i, z.1 i
  label : Option (Fin p) ↪ I
  branches : ∀ z ∈ closedBall 0 1, ∀ i, map z ∈ S.component i ↔
    ∃ j, label j = i ∧ z.1 j = 0
/-- The upper semicontinuous potential corrected by a local potential of
the background form is subharmonic on every holomorphic disc. -/
@[expose] def Normalized (t : ℂ) (u : X → EReal) : Prop :=
  UpperSemicontinuousOn u (S.fibre t) ∧ sSup (u '' S.fibre t) = 0 ∧
    ∀ V ∈ S.frames, ∀ Ω : Set ℂ, IsOpen Ω → ∀ f : ℂ → X,
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ω f Ω → MapsTo f Ω (S.fibre t ∩ V.domain) →
        CircleSubmeanOn (fun z => u (f z) + ((V.pot (f z) / logLength t : ℝ) : EReal)) Ω
end Family
end
variable {E X I ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [Fintype I] {d : ℕ}

/-- Theorem 2.9. The bound (4) is needed on a fixed finite collection of
adapted charts, restricted to pieces covering the nearby fibres. -/
theorem theorem_2_9_cover (S : Family E X I d) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) (μ : ℂ → Measure X)
    (s : Finset ι) (P : ι → S.Polydisc)
    (hV : ∀ i ∈ s, ∃ V ∈ S.frames, MapsTo (P i).map (closedBall 0 1) V.domain)
    (U : ι → ℂ → Set X)
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ i ∈ s, U i t)
    (hμ : ∀ i ∈ s, ∃ R C : ℝ, 0 < R ∧ R < 1 ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in S.fibre t ∩ U i t, f x ∂μ t) ≤
          ENNReal.ofReal (C / logLength t ^ S.exponent a) *
            ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / (P i).a) z‖ ≤ R ∧
              (P i).map (cartesianFibre (t / (P i).a) z) ∈ U i t},
              independentWeight (t / (P i).a) (a ∘ (P i).label) z * polarDensity z *
                f ((P i).map (cartesianFibre (t / (P i).a) z))) :
    ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ u : X → EReal, S.Normalized t u →
        (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by sorry
end Snc

/-! ## Theorem 2.9 with automatic selection of the covering pieces
Radii and charts are chosen before weights and measures. A stratum is
a neighbourhood of a central intersection with smaller closed tubes
of deeper intersections removed.
-/
namespace Snc
variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ}
namespace Family
variable (S : Family E X I d)
namespace Polydisc
variable {S} (P : S.Polydisc)
/-- Image of the open concentric polydisc of half the radius. -/
@[expose] def small : Set X := P.map '' ball 0 (1 / ↑(2 : ℕ))
/-- Labels of the components passing through the centre. -/
@[expose] def labels : Finset I := Finset.univ.map P.label
/-- The closed coordinate polydisc lies in one potential domain. -/
@[expose] def Framed : Prop :=
  ∃ V ∈ S.frames, MapsTo P.map (closedBall 0 1) V.domain
end Polydisc
/-- Common intersection of the components indexed by J. -/
@[expose] def intersection (J : Finset I) : Set X :=
  {x | ∀ i ∈ J, x ∈ S.component i}
variable [Fintype I]
/-- Nonempty index sets with nonempty common intersection. -/
@[expose] def strata : Finset (Finset I) := by
  classical
  exact Finset.univ.filter fun J => J.Nonempty ∧ (S.intersection J).Nonempty
/-- Strictly larger index sets with a nonempty intersection. -/
@[expose] def deeper (J : Finset I) : Finset (Finset I) := by
  classical
  exact S.strata.filter fun K => J ⊂ K
/-- Open tube around the intersection with smaller closed tubes removed. -/
@[expose] def region (ρ : Finset I → ℝ) (J : Finset I) : Set X :=
  thickening (ρ J) (S.intersection J) \
    ⋃ K ∈ S.deeper J, cthickening (ρ K / ↑(2 : ℕ)) (S.intersection K)
end Family
end Snc
namespace Snc
variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] {d : ℕ}
namespace Family
variable {S : Family E X I d}
/-- Part of the half-radius chart belonging to its labelled region. -/
@[expose] def Polydisc.piece (P : S.Polydisc) (ρ : Finset I → ℝ) : Set X :=
  P.small ∩ S.region ρ P.labels
variable [MeasurableSpace X]
/-- The measure domination (4), tested on nonnegative measurable functions. -/
@[expose] def Polydisc.StratumBound (P : S.Polydisc) (ρ : Finset I → ℝ)
    (a : I → ℝ) (μ : ℂ → Measure X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ f : X → ℝ≥0∞, Measurable f →
    (∫⁻ x in S.fibre t ∩ P.piece ρ, f x ∂μ t) ≤
      ENNReal.ofReal (C / logLength t ^ S.exponent a) *
        ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / P.a) z‖ < 1 / ↑(2 : ℕ) ∧
            P.map (cartesianFibre (t / P.a) z) ∈ S.region ρ P.labels},
          independentWeight (t / P.a) (a ∘ P.label) z * polarDensity z *
            f (P.map (cartesianFibre (t / P.a) z))
end Family
variable [MeasurableSpace X] [BorelSpace X]
/-- Formula (4) is tested only on the chart pieces in the selected strata. -/
theorem theorem_2_9_strata (S : Family E X I d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : Finset I → ℝ) (s : Finset S.Polydisc),
      (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧ (∀ P ∈ s, P.Framed) ∧
      (∀ J ∈ S.strata, S.region ρ J ⊆ ⋃ P ∈ s, ⋃ (_ : P.labels = J), P.piece ρ) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ) ∧
      ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → (∃ i, a i = 0) → ∀ μ : ℂ → Measure X,
        (∀ P ∈ s, P.StratumBound ρ a μ) →
        ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
          ∀ u : X → EReal, S.Normalized t u →
            (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by sorry
end Snc
section

/-! ## The fibre volume and the Fubini–Study potential
The ambient coefficient is divided by the vertical derivative of the
parameter. The graph is over the remaining independent coordinates.
-/
variable {I : Type*} [Fintype I]
/-- Sum of the squared absolute values of the homogeneous coordinates. -/
@[expose] def sectionMass (v : I → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2
/-- Local Fubini–Study potential divided by the chosen tensor power. -/
@[expose] def fsPotential (m : ℕ) (v : I → ℂ) : ℝ :=
  Real.log (sectionMass v) / m
end
section
variable {p q d : ℕ} {Y : Type*}
/-- Delete the coordinate solved for in a fibre graph. -/
@[expose] def independentProjection (w : Ambient p q) : LogSpace p q :=
  (fun j => w.1 (some j), w.2)
/-- Complex partial derivative of the base parameter in the dependent coordinate. -/
@[expose] def basePartial (t : Y → ℂ) (f : Ambient p q → Y) (w : Ambient p q) : ℂ :=
  deriv (fun u : ℂ => t (f (Function.update w.1 none u, w.2))) (w.1 none)
variable [MeasurableSpace Y]
/-- Relative volume in each graph is the squared quotient density in Cartesian variables. -/
@[expose] def GraphDensityAt (vol : Measure Y) (t : Y → ℂ) (s : ℂ)
    (f : Ambient p q → Y) (V : Set (Ambient p q)) (g : Ambient p q → ℂ) : Prop :=
  ∀ U : Set (LogSpace p q), IsOpen U → ∀ σ : LogSpace p q → Ambient p q,
    DifferentiableOn ℂ σ U → MapsTo σ U V →
    (∀ z ∈ U, independentProjection (σ z) = z) → (∀ z ∈ U, t (f (σ z)) = s) →
    (∀ z ∈ U, basePartial t f (σ z) ≠ 0) →
    ∀ h : Y → ℝ≥0∞, Measurable h →
      (∫⁻ y in (f ∘ σ) '' U, h y ∂vol) =
        ∫⁻ z in U, ENNReal.ofReal (‖g (σ z) / basePartial t f (σ z)‖ ^ 2) * h (f (σ z))
/-- Ordering of the branch and transverse indices in an ambient frame. -/
@[expose] def ambientIndex (h : p + q + 1 = d) : Option (Fin p) ⊕ Fin q ≃ Fin d :=
  ((Equiv.sumCongr (finSuccEquiv p).symm (Equiv.refl (Fin q))).trans finSumFinEquiv).trans
    (finCongr ((Nat.add_right_comm p 1 q).trans h))
/-- The corresponding ordered basis of the coordinate space. -/
@[expose] def ambientBasis (h : p + q + 1 = d) : Module.Basis (Fin d) ℂ (Ambient p q) :=
  ((Pi.basisFun ℂ (Option (Fin p))).prod (Pi.basisFun ℂ (Fin q))).reindex (ambientIndex h)
end
section
variable {X : Type*} [MeasurableSpace X]
/-- Divide a measure by its mass, used with positive finite mass. -/
@[expose] def normalizedMeasure (μ : Measure X) : Measure X := (μ univ)⁻¹ • μ
end

/-! ## Pullback and tangent evaluation of exterior differentials -/
section
variable {S T : Type*} [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T]
/-- Exterior multiplication over the target, with scalars restricted to the source. -/
@[expose] def restrictWedge (S T : Type*) [CommRing S] [CommRing T]
    [Algebra ℂ T] [Algebra S T] (n : ℕ) :
    Ω[T⁄ℂ] [⋀^Fin n]→ₗ[S] ⋀[T]^n Ω[T⁄ℂ] where
  toMultilinearMap := (exteriorPower.ιMulti T n).toMultilinearMap.restrictScalars S
  map_eq_zero_of_eq' u _ _ h he := (exteriorPower.ιMulti T n).map_eq_zero_of_eq u h he
/-- Apply the induced map on differentials before exterior multiplication. -/
@[expose] def mapWedge (φ : S →ₐ[ℂ] T) (n : ℕ) :
    letI := φ.toAlgebra
    Ω[S⁄ℂ] [⋀^Fin n]→ₗ[S] ⋀[T]^n Ω[T⁄ℂ] :=
  letI := φ.toAlgebra
  haveI : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  (restrictWedge S T n).compLinearMap (KaehlerDifferential.map ℂ ℂ S T)
/-- Pullback on exterior powers of absolute Kähler differentials over the complex field. -/
@[expose] def pullForm (φ : S →ₐ[ℂ] T) (n : ℕ) :
    ⋀[S]^n Ω[S⁄ℂ] →ₛₗ[φ.toRingHom] ⋀[T]^n Ω[T⁄ℂ] :=
  letI := φ.toAlgebra
  let L := exteriorPower.alternatingMapLinearEquiv (mapWedge φ n)
  { toFun := L
    map_add' := map_add L
    map_smul' := fun a η => map_smul L a η }
end
section
variable {S : Type*} [CommRing S] [Algebra ℂ S] {d : ℕ}
/-- A tangent vector as a complex derivation with scalar action at the given point. -/
abbrev TangentDerivation (x : S →ₐ[ℂ] ℂ) :=
  letI := x.toAlgebra
  Derivation ℂ S ℂ
/-- The determinant on d complex coordinate vectors with scalars restricted to S. -/
@[expose] def detOver (S : Type*) [CommRing S] [Algebra S ℂ] (d : ℕ) :
    (Fin d → ℂ) [⋀^Fin d]→ₗ[S] ℂ where
  toMultilinearMap :=
    (Matrix.detRowAlternating (R := ℂ) (n := Fin d)).toMultilinearMap.restrictScalars S
  map_eq_zero_of_eq' v _ _ h he := Matrix.detRowAlternating.map_eq_zero_of_eq v h he
variable (x : S →ₐ[ℂ] ℂ) (v : Fin d → TangentDerivation x)
/-- Alternating evaluation of d one-forms on the ordered tangent vectors. -/
@[expose] def tangentAlternating :
    letI := x.toAlgebra
    Ω[S⁄ℂ] [⋀^Fin d]→ₗ[S] ℂ :=
  letI := x.toAlgebra
  (detOver S d).compLinearMap (LinearMap.pi fun j => (v j).liftKaehlerDifferential)
/-- Evaluation of an exterior differential on an ordered tangent frame. -/
@[expose] def evalDifferential : ⋀[S]^d Ω[S⁄ℂ] →ₛₗ[x.toRingHom] ℂ :=
  letI := x.toAlgebra
  let L := exteriorPower.alternatingMapLinearEquiv (tangentAlternating x v)
  { toFun := L
    map_add' := map_add L
    map_smul' := fun a η => map_smul L a η }
end

/-! ## The marked curve and the given polarized algebraic family -/
namespace Reduction
section
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
/-- A complex point of the affine scheme with coordinate ring R. -/
abbrev ComplexPoint (R : Type*) [CommRing R] [Algebra ℂ R] := R →ₐ[ℂ] ℂ
noncomputable scoped instance complexPointTopology : TopologicalSpace (ComplexPoint R) :=
  TopologicalSpace.induced (fun p : ComplexPoint R => (p : R → ℂ)) inferInstance
namespace ComplexPoint
/-- Holomorphic dependence tested by every regular function. -/
@[expose] def HolomorphicAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : E → ComplexPoint R) (x : E) : Prop :=
  ∀ r, AnalyticAt ℂ (fun z => a z r) x
/-- The kernel of a complex point is prime. -/
scoped instance pointKernelPrime (p : ComplexPoint S) : (RingHom.ker p.toRingHom).IsPrime :=
  RingHom.ker_isPrime _
/-- The underlying prime of an affine complex point. -/
@[expose] def prime (p : ComplexPoint R) : PrimeSpectrum R :=
  ⟨RingHom.ker p.toRingHom, inferInstance⟩
end ComplexPoint
end
section
variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k : ℕ}
namespace ComplexPoint
open MvPolynomial
variable {ι : Type*}
theorem eval₂Hom_smul (p : ComplexPoint R) (z : ι → ℂ) (c : ℂ) (f : MvPolynomial ι R) :
    eval₂Hom p.toRingHom z (c • f) = c • eval₂Hom p.toRingHom z f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_apply, eval₂Hom_C]
  exact congrArg (· * _) (p.commutes c)
/-- Evaluation of a polynomial at a complex base point and a vector. -/
noncomputable def polynomialPoint (p : ComplexPoint R) (z : ι → ℂ) :
    ComplexPoint (MvPolynomial ι R) :=
  AlgHom.mk' (eval₂Hom p.toRingHom z) (eval₂Hom_smul p z)
theorem polynomialPoint_X (p : ComplexPoint R) (z : ι → ℂ) (i : ι) :
    polynomialPoint p z (X i) = z i := eval₂Hom_X' _ _ i
end ComplexPoint
/-- A chart about zero in which the given regular function is the parameter. -/
structure CurveChart (s : R) where
  chart : OpenPartialHomeomorph ℂ (ComplexPoint R)
  zero : 0 ∈ chart.source
  holomorphic : ∀ z ∈ chart.source, ComplexPoint.HolomorphicAt (chart : ℂ → ComplexPoint R) z
  parameter : ∀ z ∈ chart.source, chart z s = z
namespace Projective
/-- Homogeneous coordinate vectors. -/
abbrev Vec (d : ℕ) := Fin d → ℂ
/-- Complex lines in the coordinate space. -/
abbrev Point (d : ℕ) := Projectivization ℂ (Vec d)
/-- The affine patch where the i-th coordinate is nonzero. -/
@[expose] def patch (i : Fin d) : Set (Point d) := {x | x.rep i ≠ 0}
/-- Representative of a line with i-th coordinate one on its patch. -/
@[expose] noncomputable def lift (i : Fin d) (x : Point d) : Vec d := (x.rep i)⁻¹ • x.rep
theorem cover (x : Point d) : ∃ i, x ∈ patch i := by
  by_contra hn
  apply x.rep_ne_zero
  exact funext fun i => not_not.mp fun h => hn ⟨i, h⟩
scoped instance instMeasurablePoint (d : ℕ) : MeasurableSpace (Point d) := borel _
/-- Supremum zero and the submean test after adding the scaled Fubini–Study potential. -/
@[expose] def Normalized (K : Set (Point d)) (m : ℕ) (t : ℂ) (u : Point d → EReal) : Prop :=
  UpperSemicontinuousOn u K ∧ sSup (u '' K) = 0 ∧
  ∀ U : Set ℂ, IsOpen U → ∀ g : ℂ → Point d, MapsTo g U K →
    ∀ v : ℂ → Vec d, DifferentiableOn ℂ v U →
      (∀ z ∈ U, ∃ h : v z ≠ 0, Projectivization.mk ℂ (v z) h = g z) →
      ∀ i, (∀ z ∈ U, v z i = 1) →
        CircleSubmeanOn (fun z => u (g z) +
          ((fsPotential m (v z) / logLength t : ℝ) : EReal)) U
end Projective
end
end Reduction
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective
namespace Paper
section
variable {p q d : ℕ}
/-- Insert the base parameter in place of the constant normalized coordinate. -/
@[expose] noncomputable def directAffine (i : Fin d) (x : ℂ × Point d) : Vec d :=
  Function.update (lift i x.2) i x.1
/-- Analytic graph coordinates admitting an analytic left inverse locally. -/
@[expose] def ProjectiveParam (f : Ambient p q → ℂ × Point d) (w : Ambient p q) : Prop :=
  ContinuousAt f w ∧ ∃ i : Fin d, (f w).2 ∈ patch i ∧
    AnalyticAt ℂ (directAffine i ∘ f) w ∧
    ∃ g : Vec d → Ambient p q, AnalyticAt ℂ g (directAffine i (f w)) ∧
      ∀ᶠ z in 𝓝 w, g (directAffine i (f z)) = z
end
variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d : ℕ}
/-- Evaluate a polynomial over the base on a normalized affine patch. -/
@[expose] def regularValue (A : CurveChart s) (i : Fin d) (P : MvPolynomial (Fin d) R)
    (y : ℂ × Point d) : ℂ :=
  ComplexPoint.polynomialPoint (A.chart y.1) (lift i y.2) P
/-- Project the normalized volume from a single fibre to projective space. -/
@[expose] def projectVolume (ν : Measure (ℂ × Point d)) : Measure (Point d) :=
  (normalizedMeasure ν).map Prod.snd
end Paper

/-! ## Relative projective space and its complex points
On the standard open D₊(Xᵢ), normalized coordinates are Xₗ / Xᵢ.
A complex line determines a morphism from Spec ℂ by evaluation
of degree-zero fractions. The fibre consists of precisely those
lines for which the morphism factors through the given immersion.
-/
open AlgebraicGeometry CategoryTheory
namespace ProjectiveScheme
attribute [local instance] MvPolynomial.gradedAlgebra
section
open MvPolynomial HomogeneousLocalization
variable (T : Type*) [CommRing T] {d : ℕ}
/-- Standard grading of the homogeneous coordinate ring. -/
abbrev grading (d : ℕ) := homogeneousSubmodule (Fin d) T
/-- Degree-zero part of localization at the i-th homogeneous variable. -/
abbrev Affine (i : Fin d) := HomogeneousLocalization.Away (grading T d) (X i)
/-- Constant polynomials regarded as elements of degree zero. -/
@[expose] def constants (d : ℕ) : T →+* grading T d 0 where
  toFun t := ⟨C t, isHomogeneous_C _ _⟩
  map_one' := Subtype.ext (map_one C)
  map_mul' x y := Subtype.ext (map_mul C x y)
  map_zero' := Subtype.ext (map_zero C)
  map_add' x y := Subtype.ext (map_add C x y)
theorem mem_one (i : Fin d) : X i ∈ grading T d 1 := isHomogeneous_X T i
/-- The regular function Xₗ/Xᵢ on the i-th standard patch. -/
@[expose] def ratio (i l : Fin d) : Affine T i :=
  Away.mk (grading T d) (mem_one T i) 1 (X l) (by simpa using mem_one T l)
/-- Substitute all normalized coordinate ratios into a polynomial. -/
@[expose] def normalize (i : Fin d) : MvPolynomial (Fin d) T →+* Affine T i :=
  eval₂Hom ((algebraMap (grading T d 0) (Affine T i)).comp (constants T d)) (ratio T i)
/-- Relative projective space of lines, constructed by Proj. -/
abbrev Space (d : ℕ) := Proj (grading T d)
/-- The standard open D₊(Xᵢ). -/
abbrev standard (i : Fin d) : (Space T d).Opens := Proj.basicOpen (grading T d) (X i)
/-- Normalized polynomial functions as sections on the standard open. -/
@[expose] def sectionMap (i : Fin d) :
    MvPolynomial (Fin d) T →+* Γ(Space T d, standard T i) :=
  (Proj.awayToSection (grading T d) (X i)).hom.comp (normalize T i)
end
section
universe u
variable (T : Type u) [CommRing T] {d : ℕ}
/-- The structural projection of relative projective space. -/
@[expose] def projection (d : ℕ) : Space T d ⟶ Spec (.of T) :=
  Proj.toSpecZero (grading T d) ≫ Spec.map (CommRingCat.ofHom (constants T d))
variable {T} {Z : Scheme.{u}} (f : Z ⟶ Space T d)
/-- Preimage of the chosen standard open. -/
abbrev chart (i : Fin d) : Z.Opens := f ⁻¹ᵁ standard T i
/-- Composite with the structural projection. -/
abbrev structureMap := f ≫ projection T d
end
section
open MvPolynomial HomogeneousLocalization
variable {T : Type*} [CommRing T] [Algebra ℂ T] {d : ℕ}
  (q : ComplexPoint T) (P : Point d)
/-- Evaluate a homogeneous fraction wherever its denominator is nonzero. -/
@[expose] def atAway {g : MvPolynomial (Fin d) T}
    (hg : q.polynomialPoint P.rep g ≠ 0) : Away (grading T d) g →+* ℂ :=
  (Localization.awayLift (q.polynomialPoint P.rep).toRingHom g (isUnit_iff_ne_zero.mpr hg)).comp
    (algebraMap _ (Localization.Away g))
variable {P} {i : Fin d}
/-- Evaluate a regular function on a standard patch containing the point. -/
@[expose] def atChart (hi : P ∈ patch i) : Affine T i →+* ℂ :=
  atAway q P (g := X i) (by rw [ComplexPoint.polynomialPoint_X]; exact hi)
end
section
open MvPolynomial
variable {T : Type} [CommRing T] [Algebra ℂ T] {d : ℕ}
  {P : Point d} {i : Fin d} (q : ComplexPoint T)
/-- Spectrum of the field of complex numbers. -/
abbrev ground := Spec (CommRingCat.of ℂ)
/-- The morphism determined by the complex algebra homomorphism q. -/
@[expose] def basePoint : ground ⟶ Spec (.of T) := Spec.map (CommRingCat.ofHom q.toRingHom)
/-- The point of relative projective space computed in the given patch. -/
@[expose] def pointAt (hi : P ∈ patch i) : ground ⟶ Space T d :=
  Spec.map (CommRingCat.ofHom (atChart q hi)) ≫
    Proj.awayι (grading T d) (X i) (mem_one T i) one_pos
/-- A homogeneous line over q as a scheme point, using a patch containing it. -/
@[expose] def point (P : Point d) : ground ⟶ Space T d :=
  pointAt q (Projective.cover P).choose_spec
end
section
variable {T : Type} [CommRing T] [Algebra ℂ T] {d : ℕ} {Z : Scheme.{0}}
    (f : Z ⟶ Space T d) (q : ComplexPoint T)
/-- Projective points of the complex fibre admitting a lift to Z. -/
@[expose] def fibre : Set (Point d) :=
  {P | ∃ x : ground ⟶ Z, x ≫ structureMap f = basePoint q ∧ x ≫ f = point q P}
end

/-! ## A generating section of the absolute canonical bundle
Use exterior powers of Kähler differentials on the affine opens
of the total space. The restriction maps come from its structure sheaf.
-/
variable {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ))
/-- Sections over an affine open with the structure morphism recorded. -/
abbrev AffineSections (_π : X ⟶ Spec (.of ℂ)) (U : X.affineOpens) : Type := Γ(X, U.val)
/-- The scalar homomorphism induced by the structure morphism. -/
@[expose] def affineScalars (U : X.affineOpens) : CommRingCat.of ℂ ⟶ Γ(X, U.val) :=
  Spec.preimage (U.property.fromSpec ≫ π)
theorem spec_affineScalars (U : X.affineOpens) :
    Spec.map (affineScalars π U) = U.property.fromSpec ≫ π :=
  Spec.map_preimage _
/-- The complex algebra structure on the affine section ring. -/
@[expose, instance_reducible] def affineSectionAlgebra (U : X.affineOpens) :
    Algebra ℂ (AffineSections π U) :=
  (affineScalars π U).hom.toAlgebra
attribute [local instance] affineSectionAlgebra
theorem affineScalars_restrict {U V : X.affineOpens} (h : V ≤ U) :
    affineScalars π U ≫ X.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op =
      affineScalars π V := by
  apply Spec.map_injective
  rw [Spec.map_comp, spec_affineScalars, spec_affineScalars]
  exact IsAffineOpen.map_fromSpec_assoc U.property V.property _ π
/-- Restriction homomorphism for nested affine opens. -/
@[expose] def affineRestriction {U V : X.affineOpens} (h : V ≤ U) :
    AffineSections π U →ₐ[ℂ] AffineSections π V where
  __ := (X.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op).hom
  commutes' c := ConcreteCategory.congr_hom (affineScalars_restrict π h) c
/-- Generators of exterior powers on the affine basis compatible with restriction. -/
structure GlobalGenerator (π : X ⟶ Spec (.of ℂ)) (n : ℕ) where
  /-- One exterior form on each affine open of the scheme. -/
  form : ∀ U : X.affineOpens, ⋀[AffineSections π U]^n Ω[AffineSections π U⁄ℂ]
  /-- Each form generates the indicated exterior power. -/
  generates : ∀ U, Submodule.span (AffineSections π U) {form U} = ⊤
  /-- Agreement under all inclusions of affine opens. -/
  restrict_form : ∀ {U V : X.affineOpens} (h : V ≤ U),
    pullForm (affineRestriction π h) n (form U) = form V
end ProjectiveScheme

/-! ## The given family over the full punctured curve
Only the marked point is removed. The given power of the polarization
fixes the embedding and thus the local Fubini–Study potentials.
-/
open ProjectiveScheme
namespace Punctured
attribute [local instance] MvPolynomial.gradedAlgebra affineSectionAlgebra
variable {R : Type} [CommRing R] [Algebra ℂ R] (p : ComplexPoint R)
theorem isClosed_marked : IsClosed ({p.prime} : Set (PrimeSpectrum R)) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    (RingHom.ker_isMaximal_of_surjective p.toRingHom fun z => ⟨algebraMap ℂ R z, p.commutes z⟩)
/-- Complement of the marked closed point in the affine curve. -/
@[expose] def curve : (Spec (.of R)).Opens :=
  ⟨({p.prime} : Set (PrimeSpectrum R))ᶜ, (isClosed_marked p).isOpen_compl⟩
/-- Relative projective space restricted to the punctured curve. -/
abbrev ambient (d : ℕ) : (Space R d).Opens :=
  projection R d ⁻¹ᵁ curve p
/-- Projection to the punctured curve. -/
abbrev project (d : ℕ) : (ambient p d).toScheme ⟶ (curve p).toScheme :=
  projection R d ∣_ curve p
variable {p} {s : R} {d n a b : ℕ} {Z : Scheme.{0}} (f : Z ⟶ (ambient p d).toScheme)
/-- The given embedding composed with the open inclusion. -/
abbrev embedding : Z ⟶ Space R d := f ≫ (ambient p d).ι
/-- The family over the punctured curve. -/
abbrev family : Z ⟶ (curve p).toScheme := f ≫ project p d
/-- The same structure map composed with the inclusion of the punctured curve. -/
abbrev toBase : Z ⟶ Spec (.of R) := structureMap (embedding f)
/-- The induced structure morphism over the complex field. -/
abbrev toComplex : Z ⟶ ground := toBase f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
/-- Complex points on the given fibre in their projective coordinates. -/
abbrev fibre (q : ComplexPoint R) := ProjectiveScheme.fibre (embedding f) q

/-! ## Formula (2) and the uniform estimate
Use the affine opens where the parameter and one homogeneous coordinate
are nonzero. In every parametrization evaluate the absolute top form
on tangent derivations of the given scheme, and divide by the indicated
derivative of the parameter to obtain the fibre density.
-/
/-- Standard affine patch restricted to the principal open of the base parameter. -/
@[expose] def domain (s : R) (i : Fin d) : Z.Opens :=
  (toBase f ⁻¹ᵁ PrimeSpectrum.basicOpen s) ⊓ chart (embedding f) i
/-- A normalized polynomial restricted to the given affine open of the family. -/
@[expose] def sectionValue (i : Fin d) (U : Z.affineOpens)
    (h : U.val ≤ chart (embedding f) i) (P : MvPolynomial (Fin d) R) :
    AffineSections (toComplex f) U :=
  ((embedding f).appLE (standard R i) U.val h).hom (sectionMap R i P)
section
variable (A : CurveChart s) (η : GlobalGenerator (toComplex f) (n + 1))
/-- All pairs of a punctured chart parameter and a point of its fibre. -/
@[expose] def locus : Set (ℂ × Point d) :=
  {z | z.1 ∈ A.chart.source ∧ z.1 ≠ 0 ∧ z.2 ∈ fibre f (A.chart z.1)}
/-- The top form on the tangent frame obtained by differentiating the chart. -/
@[expose] def HasCoefficient (h : a + b + 1 = n + 1)
    (g : Ambient a b → ℂ × Point d) (w : Ambient a b) (c : ℂ) : Prop :=
  ∃ i : Fin d, (g w).2 ∈ patch i ∧
    ∃ (U : Z.affineOpens) (hU : U.val = domain f s i)
      (x : ComplexPoint (AffineSections (toComplex f) U))
      (v : Fin (n + 1) → TangentDerivation x),
    (∀ P, x (sectionValue f i U (hU.le.trans inf_le_right) P) =
      Paper.regularValue A i P (g w)) ∧
    (∀ P j, v j (sectionValue f i U (hU.le.trans inf_le_right) P) =
      fderiv ℂ (Paper.regularValue A i P ∘ g) w (ambientBasis h j)) ∧
    evalDifferential x v (η.form U) = c
/-- Support and all local graph formulas for the unnormalized relative volume. -/
@[expose] def VolumeAt (t : ℂ) (ν : Measure (ℂ × Point d)) : Prop :=
  ν ({t} ×ˢ fibre f (A.chart t))ᶜ = 0 ∧
  ∀ {a b : ℕ} (h : a + b + 1 = n + 1) (g : Ambient a b → ℂ × Point d)
    (V : Set (Ambient a b)) (c : Ambient a b → ℂ),
    IsOpen V → InjOn g V → (∀ w ∈ V, g w ∈ locus f A ∧
      Paper.ProjectiveParam g w ∧ HasCoefficient f A η h g w (c w)) →
    GraphDensityAt ν Prod.fst t g V c
end
/-- Equations (1) and (2), uniformly in both the generator and the test potential. -/
@[expose] def Estimate (A : CurveChart s) (n m : ℕ) : Prop :=
  ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
    ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
    ∃ μ : Measure (Point d), IsProbabilityMeasure μ ∧ μ (fibre f (A.chart t))ᶜ = 0 ∧
      (∀ η : GlobalGenerator (toComplex f) (n + 1), ∃ ν : Measure (ℂ × Point d),
        (∀ ν', VolumeAt f A η t ν' ↔ ν' = ν) ∧
        0 < ν univ ∧ ν univ < ⊤ ∧ Paper.projectVolume ν = μ) ∧
      ∀ u : Point d → EReal, Normalized (fibre f (A.chart t)) m t u →
        (∫⁻ x in fibre f (A.chart t), Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C
variable [IsClosedImmersion f]

/-- Theorem 1.3 with any regular local parameter at the marked point. -/
theorem theorem_1_3_parameter [Algebra.Smooth ℂ R] [SmoothOfRelativeDimension n (family f)]
    (A : CurveChart s) (hA : A.chart 0 = p) (m : ℕ) (hm : 0 < m)
    (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) : Estimate f A n m := by sorry

/-- Theorem 1.3 starting with the given smooth curve and family. -/
theorem theorem_1_3
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n (family f)]
    (m : ℕ) (hm : 0 < m) (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧ Estimate f A n m := by sorry

/-! ## The absolute embedding chosen in §1
The total space need only be locally closed in absolute projective
space. Its relative closed immersion is constructed in the conclusion.
-/
variable (π : Z ⟶ (curve p).toScheme) (e : Z ⟶ Space ℂ d)
/-- The given family viewed over the entire affine curve. -/
abbrev affineBase := π ≫ (curve p).ι
/-- The structure map to the complex ground scheme. -/
abbrev complexBase := affineBase π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
/-- Image of the given complex fibre in the fixed absolute projective space. -/
@[expose] def projectiveFibre (q : ComplexPoint R) : Set (Point d) :=
  {P | ∃ x : ground ⟶ Z, x ≫ affineBase π = basePoint q ∧
    x ≫ e = point (AlgHom.id ℂ ℂ) P}
variable [IsProper π] [IsImmersion e] [SmoothOfRelativeDimension n π]

/-- Theorem 1.3 for a fixed immersion over the complex numbers. -/
theorem theorem_1_3_absolute
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    (h : e ≫ projection ℂ d = complexBase π)
    (m : ℕ) (hm : 0 < m) (hc : ∀ q, q ≠ p → IsConnected (projectiveFibre π e q))
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ f : Z ⟶ (ambient p d).toScheme, IsClosedImmersion f ∧ family f = π ∧
      (∀ q, fibre f q = projectiveFibre π e q) ∧
      (∀ (q : ComplexPoint R) (x : ground ⟶ Z), x ≫ affineBase π = basePoint q →
        ∀ P, x ≫ embedding f = point q P ↔ x ≫ e = point (AlgHom.id ℂ ℂ) P) ∧
      ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧ Estimate f A n m := by sorry

/-! ## Complex points of the original fibre
The topology is generated by values of regular functions on opens.
-/
/-- A point with source the spectrum of the complex field. -/
@[ext] structure SchemePoint (Z : Scheme.{0}) where
  hom : ground ⟶ Z
namespace SchemePoint
variable {Z : Scheme.{0}} {U : Z.Opens}
/-- The underlying point of the scheme. -/
abbrev base (x : SchemePoint Z) : Z := x.hom default
theorem top_le_preimage (x : SchemePoint Z) (hx : x.base ∈ U) : ⊤ ≤ x.hom ⁻¹ᵁ U := by
  intro z _
  rw [Subsingleton.elim z default]
  exact hx
/-- Evaluation map at a complex point of the indicated open. -/
@[expose] def evalAt (x : SchemePoint Z) (hx : x.base ∈ U) : Γ(Z, U) →+* ℂ :=
  (x.hom.appLE U ⊤ (x.top_le_preimage hx) ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom
/-- Value of a regular function, extended by zero outside its domain. -/
@[expose] def value (r : Γ(Z, U)) (x : SchemePoint Z) : ℂ := by
  classical
  exact if hx : x.base ∈ U then x.evalAt hx r else 0
/-- Complex points in the specified scheme open. -/
@[expose] def locus (U : Z.Opens) : Set (SchemePoint Z) := {x | x.base ∈ U}
/-- Tests of membership in an open and in an open range of one section. -/
@[expose] def subbasis (Z : Scheme.{0}) : Set (Set (SchemePoint Z)) :=
  {s | ∃ (U : Z.Opens) (r : Γ(Z, U)) (D : Set ℂ), IsOpen D ∧ s = locus U ∩ value r ⁻¹' D}
/-- Complex topology generated by the regular-function tests. -/
instance : TopologicalSpace (SchemePoint Z) := TopologicalSpace.generateFrom (subbasis Z)
end SchemePoint
variable (q : ComplexPoint R)
/-- Complex points over q with the topology inherited from the given scheme. -/
abbrev ComplexFibre :=
  {x : SchemePoint Z // x.hom ≫ affineBase π = basePoint q}
/-- Connectedness and nonemptiness in the complex topology. -/
@[expose] def ConnectedFibre : Prop := ConnectedSpace (ComplexFibre π q)
end Punctured

/-! ## A polarization in affine trivializations
The transition functions are units. On sections of degree m their
m-th powers act. Ampleness is the affine nonvanishing locus condition.
-/
namespace Polarization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} {U V : X.Opens}
/-- Restriction of a regular function to a smaller open. -/
abbrev res (h : U ≤ V) : Γ(X, V) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE h).op).hom
/-- A line bundle in affine trivializations with its transition cocycle. -/
structure Bundle (X : Scheme.{0}) (ι : Type) where
  U : ι → X.Opens
  cover : ⨆ i, U i = ⊤
  affine : ∀ i, IsAffineOpen (U i)
  g : ∀ i j, Γ(X, U i ⊓ U j)ˣ
  change : ∀ i j k (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k),
    res (le_inf hi hj) (g i j).val * res (le_inf hj hk) (g j k).val =
    res (le_inf hi hk) (g i k).val
namespace Bundle
section
variable {ι : Type} (L : Bundle X ι) {m : ℕ}
/-- Regular sections of the m-th tensor power written in the given trivializations. -/
structure Section (m : ℕ) where
  val : ∀ i, Γ(X, L.U i)
  agree : ∀ i j (W : X.Opens) (hi : W ≤ L.U i) (hj : W ≤ L.U j),
    res hi (val i) = res (le_inf hi hj) (L.g i j).val ^ m * res hj (val j)
namespace Section
variable {L} (s : L.Section m)
/-- The open set where the section does not vanish. -/
@[expose] def locus : X.Opens := ⨆ i, X.basicOpen (s.val i)
theorem le_locus (i : ι) : X.basicOpen (s.val i) ≤ s.locus := le_iSup (fun j => X.basicOpen (s.val j)) i
end Section
/-- Quasi-compactness and a cover by affine nonvanishing loci of positive powers. -/
@[expose] def Ample (L : Bundle X ι) : Prop :=
  CompactSpace X ∧ ∀ x : X, ∃ (m : ℕ) (_ : 0 < m) (s : L.Section m),
    x ∈ s.locus ∧ IsAffineOpen s.locus
end
variable {Z : Scheme.{0}} {ι : Type} {L : Bundle Z ι} {d m : ℕ}
/-- Pullbacks of the affine patches and coordinate ratios prescribed by the sections. -/
@[expose] def Induces (v : Fin d → L.Section m) (e : Z ⟶ Space ℂ d) : Prop :=
  ∀ i, ∃ h : e ⁻¹ᵁ standard ℂ i = (v i).locus, ∀ j k,
    res (Z.basicOpen_le ((v i).val k)) ((v i).val k) *
      res ((v i).le_locus k) (e.appLE (standard ℂ i) (v i).locus h.ge
        (sectionMap ℂ i (MvPolynomial.X j))) =
    res (Z.basicOpen_le ((v i).val k)) ((v j).val k)
end Bundle
end Polarization
namespace Punctured
attribute [local instance] MvPolynomial.gradedAlgebra
open UniformSkoda.Polarization
variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {ι : Type} {L : Bundle Z ι} {n : ℕ}
    (π : Z ⟶ (curve p).toScheme) [IsProper π]
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n π]

/-- Theorem 1.3 from the ample line bundle, before choosing any embedding. -/
theorem theorem_1_3_polarized (hL : L.Ample) (hc : ∀ q, q ≠ p → ConnectedFibre π q)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, ∃ (d : ℕ) (v : Fin d → L.Section m) (e : Z ⟶ Space ℂ d),
        IsImmersion e ∧ e ≫ projection ℂ d = complexBase π ∧ Bundle.Induces v e) ∧
      ∀ m : ℕ, 0 < m → ∀ (d : ℕ) (e : Z ⟶ Space ℂ d),
        IsImmersion e → e ≫ projection ℂ d = complexBase π →
        ∃ f : Z ⟶ (ambient p d).toScheme, IsClosedImmersion f ∧ family f = π ∧
          (∀ q, fibre f q = projectiveFibre π e q) ∧
          (∀ (q : ComplexPoint R) (x : ground ⟶ Z), x ≫ affineBase π = basePoint q →
            ∀ P, x ≫ embedding f = point q P ↔ x ≫ e = point (AlgHom.id ℂ ℂ) P) ∧
          Estimate f A n m := by sorry
end Punctured

/-! ## The Monge–Ampère equation in holomorphic charts -/
attribute [local instance 2100] CommCStarAlgebra.toNormedCommRing
attribute [local instance] NonUnitalCStarAlgebra.toNormedSpace
namespace MongeAmpere
open scoped Topology ContDiff Manifold ComplexOrder
universe u
abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)
section
variable {d n : ℕ} {M : Type*} [TopologicalSpace M]
/-- A holomorphic parametrization with a local analytic left inverse in
projective coordinates. The condition only concerns the open target. -/
@[expose] def Adapted (j : M → Point d) (e : OpenPartialHomeomorph M (Space n)) : Prop :=
  ∀ z ∈ e.target, ∃ i, j (e.symm z) ∈ patch i ∧
    AnalyticAt ℂ (lift i ∘ j ∘ e.symm) z ∧
    ∃ g : Vec d → Space n, AnalyticAt ℂ g (lift i (j (e.symm z))) ∧
      ∀ᶠ w in 𝓝 z, g (lift i (j (e.symm w))) = w
/-- The scaled local Fubini–Study weight. -/
@[expose] def weight (j : M → Point d) (m : ℕ) (t : ℂ) (i : Fin d) (x : M) : ℝ :=
  fsPotential m (lift i (j x)) / logLength t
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
end
variable {d : ℕ} {M : Type u} [TopologicalSpace M] [MeasurableSpace M]
/-- The coordinate equation has a unique solution on this fibre.
The same bound works for any choice of reference measure. -/
@[expose] def BoundedSolution (n : ℕ) (j : M → Point d) (m : ℕ) (t : ℂ)
    (μ : Measure M) (C : ℝ) : Prop :=
  (∃! φ, Equation n j m t μ φ) ∧
    ∀ φ, Equation n j m t μ φ → Continuous φ ∧ (∀ x, |φ x| ≤ C) ∧
      ∀ ν : Measure M, eLpNorm φ ⊤ ν ≤ ENNReal.ofReal C

/-- A Kähler metric from smooth strictly plurisubharmonic local
potentials whose complex Hessians agree on overlaps. -/
@[expose] def LocalKahler (n : ℕ) [ChartedSpace (Space n) M]
    (U : M → Set M) (p : M → M → ℝ) : Prop :=
  ∀ x, IsOpen (U x) ∧ x ∈ U x ∧ U x ⊆ (chartAt (Space n) x).source ∧
    PositiveIn (chartAt (Space n) x) (U x) (p x) ∧
    ∀ y ∈ U x, hessian (p x ∘ (chartAt (Space n) y).symm) (chartAt (Space n) y y) =
      hessian (p y ∘ (chartAt (Space n) y).symm) (chartAt (Space n) y y)

/-- Normalized ω-psh functions, tested by circle submeans in each
complex line of each coordinate domain. Values at poles are retained. -/
@[expose] def Psh (n : ℕ) [ChartedSpace (Space n) M]
    (U : M → Set M) (p : M → M → ℝ) (u : M → EReal) : Prop :=
  UpperSemicontinuous u ∧ sSup (range u) = 0 ∧ ∀ x, ∀ a b : Space n,
    let e := chartAt (Space n) x
    CircleSubmeanOn (fun z => u (e.symm (a + z • b)) + (p x (e.symm (a + z • b)) : EReal))
      ((fun z : ℂ => a + z • b) ⁻¹' (e '' U x))
/-- Li, Theorem 1.1 (Tian). The unique volume ν has the convention
ω^n / n!, so the displayed measure in (1) is n! times ν. -/
theorem theorem_1_1 {n : ℕ} [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
    [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {U : M → Set M} {p : M → M → ℝ} (h : LocalKahler n U p) :
    ∃ ν : Measure M, IsFiniteMeasure ν ∧ ν.IsOpenPosMeasure ∧
      (∀ ρ, (∀ x, EquationIn (chartAt (Space n) x) (U x) (p x) ρ) ↔ ρ = ν) ∧
      ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ u, Psh n U p u →
        (∫⁻ x, Skoda.exponentialWeight α (u x) ∂((n.factorial : ℝ≥0∞) • ν)) ≤ ENNReal.ofReal A := by sorry

/-- Li, Theorem 3.1. A uniform bound for normalized smooth solutions
on arbitrary compact Kähler manifolds. It suffices to impose Skoda's
estimate on smooth tests with positive definite perturbed metric. -/
theorem theorem_3_1 (n : ℕ) {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Space n) M]
      [IsManifold 𝓘(ℂ, Space n) ω M] [MeasurableSpace M] [BorelSpace M]
      [T2Space M] [CompactSpace M] (U : M → Set M) (p : M → M → ℝ), LocalKahler n U p →
      ∀ (μ : Measure M), IsProbabilityMeasure μ →
      (∀ ψ : M → ℝ, IsGreatest (range ψ) 0 → (∀ x, PositiveIn (chartAt (Space n) x) (U x) (ψ + p x)) →
        (∫⁻ y, ENNReal.ofReal (Real.exp (-α * ψ y)) ∂μ) ≤ ENNReal.ofReal A) →
      ∀ φ : M → ℝ, IsGreatest (range φ) 0 →
        (∀ x, PositiveIn (chartAt (Space n) x) (U x) (φ + p x)) →
        (∃ V : ℝ≥0∞, ∀ x, EquationIn (chartAt (Space n) x) (U x) (φ + p x) (V • μ)) →
        Continuous φ ∧ (∀ x, |φ x| ≤ C) ∧ ∀ ν : Measure M, eLpNorm φ ⊤ ν ≤ ENNReal.ofReal C := by sorry
/-- Li, Theorem 3.1 with (1) imposed on the full singular class. -/
theorem theorem_3_1_psh (n : ℕ) {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Space n) M]
      [IsManifold 𝓘(ℂ, Space n) ω M] [MeasurableSpace M] [BorelSpace M]
      [T2Space M] [CompactSpace M] (U : M → Set M) (p : M → M → ℝ), LocalKahler n U p →
      ∀ (μ : Measure M), IsProbabilityMeasure μ →
      (∀ u, Psh n U p u → (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal A) →
      ∀ φ : M → ℝ, sSup (range φ) = 0 →
        (∀ x, PositiveIn (chartAt (Space n) x) (U x) (φ + p x)) →
        (∃ V : ℝ≥0∞, ∀ x, EquationIn (chartAt (Space n) x) (U x) (φ + p x) (V • μ)) →
        Continuous φ ∧ (∀ x, |φ x| ≤ C) ∧ ∀ ν : Measure M, eLpNorm φ ⊤ ν ≤ ENNReal.ofReal C := by sorry
end MongeAmpere

/-! ## Uniform bounds on the original fibres -/
namespace Punctured
attribute [local instance] MvPolynomial.gradedAlgebra
open UniformSkoda.Polarization
variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {s : R}
section
variable {d n : ℕ} {Z : Scheme.{0}} (f : Z ⟶ (ambient p d).toScheme)
/-- Li (2) determines the probability on the actual projective
fibre. The normalized solutions have a common bound for small t. -/
@[expose] def Bound (A : CurveChart s) (n m : ℕ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
    t ∈ A.chart.source ∧ A.chart t ≠ p ∧
    ∃ μ : Measure (fibre f (A.chart t)), IsProbabilityMeasure μ ∧
      (∀ η : GlobalGenerator (toComplex f) (n + 1), ∃ ν : Measure (ℂ × Point d),
        (∀ ν', VolumeAt f A η t ν' ↔ ν' = ν) ∧ 0 < ν univ ∧ ν univ < ⊤ ∧
          Paper.projectVolume ν = μ.map Subtype.val) ∧
      MongeAmpere.BoundedSolution n Subtype.val m t μ C
variable [IsClosedImmersion f]

/-- Li 1.4 for any chosen regular parameter. -/
theorem theorem_1_4_parameter [Algebra.Smooth ℂ R] [SmoothOfRelativeDimension n (family f)]
    (A : CurveChart s) (hA : A.chart 0 = p) (m : ℕ) (hm : 0 < m)
    (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) : Bound f A n m := by sorry

/-- Li 1.4 for a projective family over the punctured smooth curve. -/
theorem theorem_1_4
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n (family f)]
    (m : ℕ) (hm : 0 < m) (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧ Bound f A n m := by sorry
end
variable {Z : Scheme.{0}} {d n : ℕ} (π : Z ⟶ (curve p).toScheme) [IsProper π]
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n π]
section
variable (e : Z ⟶ Space ℂ d) [IsImmersion e]

/-- Theorem 1.4 with a fixed absolute immersion. -/
theorem theorem_1_4_absolute
    (h : e ≫ projection ℂ d = complexBase π)
    (m : ℕ) (hm : 0 < m) (hc : ∀ q, q ≠ p → IsConnected (projectiveFibre π e q))
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ f : Z ⟶ (ambient p d).toScheme, IsClosedImmersion f ∧ family f = π ∧
      (∀ q, fibre f q = projectiveFibre π e q) ∧
      (∀ (q : ComplexPoint R) (x : ground ⟶ Z), x ≫ affineBase π = basePoint q →
        ∀ P, x ≫ embedding f = point q P ↔ x ≫ e = point (AlgHom.id ℂ ℂ) P) ∧
      ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧ Bound f A n m := by sorry
end
variable {ι : Type} {L : Bundle Z ι}

/-- Theorem 1.4 with no projective embedding given in advance. -/
theorem theorem_1_4_polarized (hL : L.Ample) (hc : ∀ q, q ≠ p → ConnectedFibre π q)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, ∃ (d : ℕ) (v : Fin d → L.Section m) (e : Z ⟶ Space ℂ d),
        IsImmersion e ∧ e ≫ projection ℂ d = complexBase π ∧ Bundle.Induces v e) ∧
      ∀ m : ℕ, 0 < m → ∀ (d : ℕ) (e : Z ⟶ Space ℂ d),
        IsImmersion e → e ≫ projection ℂ d = complexBase π →
        ∃ f : Z ⟶ (ambient p d).toScheme, IsClosedImmersion f ∧ family f = π ∧
          (∀ q, fibre f q = projectiveFibre π e q) ∧
          (∀ (q : ComplexPoint R) (x : ground ⟶ Z), x ≫ affineBase π = basePoint q →
            ∀ P, x ≫ embedding f = point q P ↔ x ≫ e = point (AlgHom.id ℂ ℂ) P) ∧
          Bound f A n m := by sorry
end Punctured
end UniformSkoda
