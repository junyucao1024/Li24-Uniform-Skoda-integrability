module

public import UniformSkoda.Polarization.Ample
public import UniformSkoda.Polarization.Family
public import UniformSkoda.Punctured.Absolute
public import UniformSkoda.Punctured.ComplexFibre

/-!
# Theorem 1.3 with a given system of sections

The family and its connectedness are stated on the original scheme
over the punctured curve. Any immersion by sections of a positive
tensor power of the polarization can be used to define the metric.
The parameter can be fixed before choosing the embedding.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set MeasureTheory Filter
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme
open UniformSkoda.Polarization

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {n m : ℕ} {Z : Scheme.{0}} {ι : Type} {L : Bundle Z ι}
    (π : Z ⟶ (curve p).toScheme) (e : L.Embedding (complexBase π) m)

/-- The fixed Fubini–Study coordinates on the original scheme, together
with the original map to the punctured curve. -/
abbrev polarizedGraph := graph π e.map e.projection_eq

theorem polarizedGraph_fibre (q : ComplexPoint R) :
    fibre (polarizedGraph π e) q = projectiveFibre π e.map q :=
  fibre_graph _ _ _ _

theorem polarizedGraph_family : family (polarizedGraph π e) = π :=
  family_graph _ _ _

theorem polarizedGraph_connected {q : ComplexPoint R} (hc : ConnectedFibre π q) :
    IsConnected (fibre (polarizedGraph π e) q) := by
  rw [polarizedGraph_fibre]
  exact hc.projective e.map e.projection_eq

variable [IsProper π] [SmoothOfRelativeDimension n π]

/-- With a parameter, the estimate holds for any fixed embedding by
sections, without a separate ampleness hypothesis on the line bundle. -/
theorem theorem_1_3_sections_parameter [Algebra.Smooth ℂ R]
    (A : CurveChart s) (hA : A.chart 0 = p) (hm : 0 < m)
    (hc : ∀ q, q ≠ p → ConnectedFibre π q)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    Estimate (polarizedGraph π e) A n m :=
  theorem_1_3_absolute_parameter π e.map e.projection_eq A hA m hm
    (fun q hq => (hc q hq).projective _ e.projection_eq) hη

variable [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]

/-- Choose a single parameter on the smooth affine curve. Each
Fubini–Study metric has its own constants. -/
theorem theorem_1_3_sections (L : Bundle Z ι)
    (hc : ∀ q, q ≠ p → ConnectedFibre π q)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      ∀ m : ℕ, 0 < m → ∀ e : L.Embedding (complexBase π) m,
        Estimate (polarizedGraph π e) A n m := by
  obtain ⟨hs, hr⟩ := smooth_dimension_of_spec (n := 1) (T := ℂ) (B := R) inferInstance
  obtain ⟨s, A, hA, h0⟩ := CurveChart.exists_of_smooth p (hr p.prime)
  exact ⟨s, A, hA, h0, fun _ hm e => theorem_1_3_sections_parameter π e A hA hm hc hη⟩

/-- The same probability measure for every holomorphic parameter
at the puncture, with the unnormalized density in that parameter. -/
theorem theorem_1_3_sections_coordinate (L : Bundle Z ι)
    (hc : ∀ q, q ≠ p → ConnectedFibre π q)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      ∀ m : ℕ, 0 < m → ∀ e : L.Embedding (complexBase π) m,
        ∃ μ : ℂ → Measure (Point e.d), ∀ ρ : ℂ → ℂ, AnalyticAt ℂ ρ 0 → ρ 0 = 0 →
          deriv ρ 0 ≠ 0 → CoordinateEstimate (polarizedGraph π e) A n m μ ρ := by
  obtain ⟨s, A, hA, h0, h⟩ := theorem_1_3_sections π L hc hη
  exact ⟨s, A, hA, h0, fun m hm e => (h m hm e).coordinates⟩

end UniformSkoda.Punctured
