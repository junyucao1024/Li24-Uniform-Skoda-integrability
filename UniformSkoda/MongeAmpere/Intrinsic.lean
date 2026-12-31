module

public import UniformSkoda.MongeAmpere.Disc
public import UniformSkoda.Intrinsic.Potential
public import UniformSkoda.Skoda.Statement
public import UniformSkoda.Intrinsic.Measure

/-!
# Testing the solution and the auxiliary functions on the original scheme

The quantifier in Theorem 1.3 includes these smooth tests. The hypotheses
on a disc refer only to regular functions on the given scheme.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open UniformSkoda.Reduction UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured.ComplexFibre

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {d n m : ℕ} {t : ℂ}
    {e : Z ⟶ Space ℂ d} {he : e ≫ projection ℂ d = complexBase π}
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) (ComplexFibre π q)]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω (ComplexFibre π q)]
    {Ω : KahlerForm n (ComplexFibre π q)}

theorem normalized_of_smooth (hj : MongeAmpere.Compatible n (toProjective (q := q) e he))
    (hΩ : MongeAmpere.IsFS (toProjective e he) m t Ω)
    {φ : ComplexFibre π q → ℝ} (hφ : Ω.IsPotential φ) (hz : Kolodziej.Normalized φ) :
    Normalized e he m t (fun x => (φ x : EReal)) := by
  refine ⟨(continuous_coe_real_ereal.comp hφ.1.continuous).upperSemicontinuous,
    MongeAmpere.sup_coe hz, ?_⟩
  intro U hU x hx i hi
  exact hΩ.circleSubmean hj hφ hU hx.1 hi (hx.differentiableOn_lift hU e he hi)

theorem smooth_skoda (hj : MongeAmpere.Compatible n (toProjective (q := q) e he))
    (hΩ : MongeAmpere.IsFS (toProjective e he) m t Ω)
    {μ : Measure (ComplexFibre π q)} {α A : ℝ}
    (hb : ∀ u, Normalized e he m t u →
      (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal A) :
    Kolodziej.SkodaBound Ω μ α A := by
  intro φ hφ hz
  simpa only [Skoda.exponentialWeight_coe] using hb _ (normalized_of_smooth hj hΩ hφ hz)

end UniformSkoda.Punctured.ComplexFibre
