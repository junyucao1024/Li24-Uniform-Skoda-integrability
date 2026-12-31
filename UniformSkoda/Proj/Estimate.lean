module

public import UniformSkoda.Proj.CanonicalEvaluation
public import UniformSkoda.Proj.Fibre

/-!
# Theorem 1.3 for a projective morphism of schemes

Use the embedding chosen in §1 of Li's paper to fix the Fubini–Study
form. Over the principal open where the local parameter is invertible
the input is a closed immersion into relative projective space. The
base map is smooth of relative dimension `n` and the complex fibres are
connected. A generating section of the canonical line is specified on
the affine cover, with the actual restriction maps of the scheme.

The conclusion concerns the very same complex points and forms. Neither
a system of defining equations nor a model over the missing point is
part of the input.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set MeasureTheory
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.ProjectiveScheme
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {s : R} {d n : ℕ} {Z : Scheme.{0}}
    (f : Z ⟶ Space (Localization.Away s) d)

/-- Pairs consisting of a local parameter value and a complex point of
the given family above it, in the fixed projective embedding. -/
@[expose] def punctured (A : CurveChart s) : Set (ℂ × Point d) :=
  {z | z.1 ∈ A.chart.source ∧ z.1 ≠ 0 ∧ ∃ q, Paper.Above A z.1 q ∧ z.2 ∈ fibre f q}

/-- Equation (2) before normalization. Use all parametrizations of open
pieces of the family and evaluate the given form in the section rings. -/
@[expose] def VolumeAt (A : CurveChart s) (η : Generator f (n + 1))
    (t : ℂ) (q : ComplexPoint (Localization.Away s)) (ν : Measure (ℂ × Point d)) : Prop :=
  ν ({t} ×ˢ fibre f q)ᶜ = 0 ∧
  ∀ {a b : ℕ} (h : a + b + 1 = n + 1) (g : Ambient a b → ℂ × Point d)
    (V : Set (Ambient a b)) (c : Ambient a b → ℂ),
    IsOpen V → InjOn g V → (∀ w ∈ V, g w ∈ punctured f A ∧
      Paper.ProjectiveParam g w ∧ HasSectionCoefficient f A η h g w (c w)) →
    GraphDensityAt ν Prod.fst t g V c

/-- The common probability measure of all generating forms and the
uniform exponential integral bound over every small nonzero fibre. -/
@[expose] def Estimate (A : CurveChart s) (n m : ℕ) : Prop :=
  ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
    ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧
    ∃ (q : ComplexPoint (Localization.Away s)) (μ : Measure (Point d)),
      (∀ q', Paper.Above A t q' ↔ q' = q) ∧ IsProbabilityMeasure μ ∧ μ (fibre f q)ᶜ = 0 ∧
      (∀ η : Generator f (n + 1), ∃ ν : Measure (ℂ × Point d),
        (∀ ν', VolumeAt f A η t q ν' ↔ ν' = ν) ∧
        0 < ν univ ∧ ν univ < ⊤ ∧ Paper.projectVolume ν = μ) ∧
      ∀ u : Point d → EReal, Normalized (fibre f q) m t u →
        (∫⁻ x in fibre f q, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C

section
variable [IsClosedImmersion f]

theorem volumeAt_iff (A : CurveChart s) (η : Generator f (n + 1))
    (t : ℂ) (q : ComplexPoint (Localization.Away s)) (ν : Measure (ℂ × Point d)) :
    VolumeAt f A η t q ν ↔
      Embedded.VolumeAt A (generatorEquiv f (n + 1) η) t q ν := by
  simp only [VolumeAt, Embedded.VolumeAt, punctured, Embedded.punctured, fibre_eq,
    hasSectionCoefficient_iff]

theorem estimate_iff (A : CurveChart s) (n m : ℕ) :
    Estimate f A n m ↔ Embedded.Estimate A (ideals f) n m := by
  simp only [Estimate, Embedded.Estimate, fibre_eq, volumeAt_iff,
    (generatorEquiv f (n + 1)).surjective.forall]

/-- Theorem 1.3 with the chosen regular parameter. Here `m` is the degree
of the power of the polarization used in the embedding. -/
theorem theorem_1_3 [Algebra.Smooth ℂ R] [SmoothOfRelativeDimension n (structureMap f)]
    (A : CurveChart s) (m : ℕ) (hm : 0 < m)
    (hc : ∀ q, IsConnected (fibre f q)) (he : Nonempty (Generator f (n + 1))) :
    Estimate f A n m := by
  refine (estimate_iff f A n m).mpr (Embedded.theorem_1_3 A (ideals f) (compatible f)
    m hm (fun i => (smooth_chart f (n := n) i).1)
    (fun i q => (smooth_chart f (n := n) i).2 q.prime) ?_
    ((nonempty_generator_iff f _).mp he))
  intro q
  rw [← fibre_eq]
  exact hc q

/-- The original structure morphism may be given separately with its
projective factorization. -/
theorem theorem_1_3_over [Algebra.Smooth ℂ R]
    (π : Z ⟶ Spec (.of (Localization.Away s))) [SmoothOfRelativeDimension n π]
    (hπ : f ≫ projection (Localization.Away s) d = π)
    (A : CurveChart s) (m : ℕ) (hm : 0 < m)
    (hc : ∀ q, IsConnected (fibre f q)) (he : Nonempty (Generator f (n + 1))) :
    Estimate f A n m := by
  subst π
  exact theorem_1_3 f A m hm hc he

end

/-- Starting with a smooth affine curve and a marked complex point, first
choose the parameter and then allow any projective family and polarization. -/
theorem theorem_1_3_at
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    (p : ComplexPoint R) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
    ∀ {d n : ℕ} {Z : Scheme.{0}} (f : Z ⟶ Space (Localization.Away s) d),
      IsClosedImmersion f → SmoothOfRelativeDimension n (structureMap f) →
      ∀ m : ℕ, 0 < m → (∀ q, IsConnected (fibre f q)) → Nonempty (Generator f (n + 1)) →
      Estimate f A n m := by
  obtain ⟨hs, hr⟩ := smooth_dimension_of_spec (n := 1) (T := ℂ) (B := R) inferInstance
  obtain ⟨s, A, ha, hs'⟩ := CurveChart.exists_of_smooth p (hr p.prime)
  exact ⟨s, A, ha, hs', fun f _ _ => theorem_1_3 f A⟩

end UniformSkoda.ProjectiveScheme
