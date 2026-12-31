module

public import UniformSkoda.Punctured.Graph
public import UniformSkoda.Punctured.ParameterCoordinate

/-!
# Theorem 1.3 for a fixed absolute projective embedding

We start from the morphism to the punctured curve and the immersion
into complex projective space chosen in §1. Relative projectivity is
obtained from properness and the immersion. The section of the canonical
bundle is supplied on the original scheme with its given complex structure.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set MeasureTheory
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {d n : ℕ} {Z : Scheme.{0}} (π : Z ⟶ (curve p).toScheme) (e : Z ⟶ Space ℂ d)
    (he : e ≫ projection ℂ d = complexBase π)

/-- The equivalence is pointwise on the given total space, so the
comparison also specifies the map from the fibre to projective space. -/
theorem graph_coordinates (q : ComplexPoint R) (x : ground ⟶ Z)
    (hx : x ≫ affineBase π = basePoint q) (P : Point d) :
    x ≫ embedding (graph π e he) = point q P ↔ x ≫ e = point (AlgHom.id ℂ ℂ) P := by
  rw [embedding_graph]
  constructor
  · intro h
    rw [← graphOverBase_coordinates π e he, ← Category.assoc, h, point_changeBase_complex]
  · intro h
    apply (isPullback_changeBase (algebraMap ℂ R) d).hom_ext
    · rw [Category.assoc, graphOverBase_coordinates, h, point_changeBase_complex]
    · rw [Category.assoc, graphOverBase_projection, hx, point_projection]

variable [IsProper π] [IsImmersion e] [SmoothOfRelativeDimension n π]

theorem theorem_1_3_absolute_parameter [Algebra.Smooth ℂ R]
    (A : CurveChart s) (hA : A.chart 0 = p) (m : ℕ) (hm : 0 < m)
    (hc : ∀ q, q ≠ p → IsConnected (projectiveFibre π e q))
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    Estimate (graph π e he) A n m := by
  have : SmoothOfRelativeDimension n (family (graph π e he)) := by
    rw [family_graph]
    infer_instance
  apply theorem_1_3_parameter _ A hA m hm
  · intro q hq
    rw [fibre_graph]
    exact hc q hq
  · rw [graph_toComplex]
    exact hη

/-- Li, Theorem 1.3 with the absolute projective embedding fixed in §1.
The relative model in projective space over the puncture complement is
constructed on the given scheme with unchanged complex coordinates. -/
theorem theorem_1_3_absolute
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    (h : e ≫ projection ℂ d = complexBase π)
    (m : ℕ) (hm : 0 < m) (hc : ∀ q, q ≠ p → IsConnected (projectiveFibre π e q))
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ f : Z ⟶ (ambient p d).toScheme, IsClosedImmersion f ∧ family f = π ∧
      (∀ q, fibre f q = projectiveFibre π e q) ∧
      (∀ (q : ComplexPoint R) (x : ground ⟶ Z), x ≫ affineBase π = basePoint q →
        ∀ P, x ≫ embedding f = point q P ↔ x ≫ e = point (AlgHom.id ℂ ℂ) P) ∧
      ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧ Estimate f A n m := by
  obtain ⟨hs, hr⟩ := smooth_dimension_of_spec (n := 1) (T := ℂ) (B := R) inferInstance
  obtain ⟨s, A, hA, h0⟩ := CurveChart.exists_of_smooth p (hr p.prime)
  refine ⟨graph π e h, inferInstance, family_graph π e h, fibre_graph π e h,
    graph_coordinates π e h, s, A, hA, h0, ?_⟩
  exact theorem_1_3_absolute_parameter π e h A hA m hm hc hη

/-- The unique normalized probability measure also works for the
metric rescaled using any fixed holomorphic parameter at the puncture. -/
theorem theorem_1_3_absolute_coordinate
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    (m : ℕ) (hm : 0 < m) (hc : ∀ q, q ≠ p → IsConnected (projectiveFibre π e q))
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ (s : R) (A : CurveChart s) (μ : ℂ → Measure (Point d)), A.chart 0 = p ∧ p s = 0 ∧
      ∀ ρ : ℂ → ℂ, AnalyticAt ℂ ρ 0 → ρ 0 = 0 → deriv ρ 0 ≠ 0 →
        CoordinateEstimate (graph π e he) A n m μ ρ := by
  have : SmoothOfRelativeDimension n (family (graph π e he)) := by
    rw [family_graph]
    infer_instance
  apply theorem_1_3_coordinate _ m hm
  · intro q hq
    rw [fibre_graph]
    exact hc q hq
  · rw [graph_toComplex]
    exact hη

end UniformSkoda.Punctured
