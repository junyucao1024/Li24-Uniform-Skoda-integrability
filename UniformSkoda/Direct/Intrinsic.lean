module

public import UniformSkoda.Direct.Projective
public import UniformSkoda.Intrinsic

/-!
# Direct propagation on the intrinsic complex fibres
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Intrinsic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MeasureTheory Filter Set
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Punctured UniformSkoda.Polarization
open scoped ENNReal Topology

attribute [local instance] MvPolynomial.gradedAlgebra
open Punctured.ComplexFibre

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {n : ℕ} (π : Z ⟶ (curve p).toScheme) [IsProper π]
    [SmoothOfRelativeDimension n π]

theorem theorem_1_3_parameter_direct [Algebra.Smooth ℂ R] {s : R} (A : CurveChart s)
    (hA : A.chart 0 = p) (hc : ∀ q, q ≠ p → ConnectedFibre π q)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1)))
    (m : ℕ) (hm : 0 < m) {d : ℕ} (e : Z ⟶ Space ℂ d) [IsImmersion e]
    (he : e ≫ projection ℂ d = complexBase π) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
      ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
        CalabiYau π A n t (probability π A n t) ∧
        ∀ u : ComplexFibre π (A.chart t) → EReal, ComplexFibre.Normalized e he m t u →
          (∫⁻ x, Skoda.exponentialWeight α (u x) ∂probability π A n t) ≤ ENNReal.ofReal C := by
  have hs : p s = 0 := hA ▸ A.parameter _ A.zero
  have : SmoothOfRelativeDimension n (family (graph π e he)) := by
    rw [family_graph]
    infer_instance
  have h : Punctured.Estimate (graph π e he) A n m := by
    apply Punctured.theorem_1_3_parameter_direct _ A hA m hm
    · intro q hq
      rw [fibre_graph]
      exact (hc q hq).projective e he
    rw [graph_toComplex]
    exact hη
  exact (h.intrinsic hs hη).independent hs

end UniformSkoda.Intrinsic
