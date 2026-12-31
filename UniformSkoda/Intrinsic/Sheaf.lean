module

public import UniformSkoda.Intrinsic.Projective
public import UniformSkoda.Intrinsic.BaseChange
public import UniformSkoda.ProjectiveMorphism
public import UniformSkoda.Polarization.SheafEmbedding

/-!
# Li §1 for a projective morphism polarized by an invertible sheaf

Use the projectivity and ampleness predicates of AxiomMath/Stacks. The
fibre connectedness test takes place on the scheme pullback. The measure
and the singular potentials live on the original set of complex points.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter MeasureTheory
open Stacks.Ample
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Punctured UniformSkoda.Polarization
open UniformSkoda.Connected
open scoped ENNReal Topology

namespace UniformSkoda.Intrinsic

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {n : ℕ} (π : Z ⟶ (curve p).toScheme)
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    {L : Z.Modules} [IsInvertibleModule Z L]

/-- Both choices in the introduction can be made on the original family.
The degree bound is independent of the local parameter. -/
theorem parameter_and_embeddings [IsProper π] (hL : IsAmple Z L) :
    (∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0) ∧
    ∀ᶠ m : ℕ in atTop, Nonempty (Sheaf.Embedding L (complexBase π) m) := by
  obtain ⟨_, hr⟩ := smooth_dimension_of_spec (n := 1) (T := ℂ) (B := R) inferInstance
  have := locallyOfFiniteType_complexBase π
  have := quasiSeparated_of_proper π
  exact ⟨CurveChart.exists_of_smooth p (hr p.prime),
    Sheaf.eventually_embedding L hL (complexBase π)⟩

variable [SmoothOfRelativeDimension n π]

/-- Li, Theorem 1.3, with the trivializing top form given on the affine
opens of the total space. The bound holds for every fixed linear system
of the chosen degree inducing an immersion. -/
theorem theorem_1_3_sheaf (hp : AlgebraicGeometry.IsProjective π) (hL : IsAmple Z L)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (Sheaf.Embedding L (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ e : Sheaf.Embedding L (complexBase π) m,
        ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
          ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
            ComplexFibre.CalabiYau π A n t (ComplexFibre.probability π A n t) ∧
            ∀ u : ComplexFibre π (A.chart t) → EReal,
              ComplexFibre.Normalized e.map e.projection_eq m t u →
              (∫⁻ x, Skoda.exponentialWeight α (u x) ∂ComplexFibre.probability π A n t) ≤
                ENNReal.ofReal C := by
  have := isProper_of_isProjective hp
  obtain ⟨⟨s, A, hA, h0⟩, he⟩ := parameter_and_embeddings π hL
  obtain ⟨hs, _⟩ := smooth_dimension_of_spec (n := 1) (T := ℂ) (B := R) inferInstance
  refine ⟨s, A, hA, h0, he, ?_⟩
  intro m hm e
  exact theorem_1_3_parameter π A hA
    (fun q hq => (connectedFibre_iff_pullback π q hq).mpr (hc q hq)) hη m hm e.map e.projection_eq

/-- The same probability under arbitrary nonconstant holomorphic changes
of parameter, even with ramification at the marked point. -/
theorem theorem_1_3_sheaf_baseChange (hp : AlgebraicGeometry.IsProjective π) (hL : IsAmple Z L)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (Sheaf.Embedding L (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ e : Sheaf.Embedding L (complexBase π) m,
        ∀ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 → φ 0 = 0 →
          (¬ ∀ᶠ z in 𝓝 (0 : ℂ), φ z = 0) → ∀ b : ℝ, 0 < b →
            ComplexFibre.ChangeEstimate e.map e.projection_eq A n m φ b := by
  have := isProper_of_isProjective hp
  obtain ⟨⟨s, A, hA, h0⟩, he⟩ := parameter_and_embeddings π hL
  obtain ⟨hs, _⟩ := smooth_dimension_of_spec (n := 1) (T := ℂ) (B := R) inferInstance
  refine ⟨s, A, hA, h0, he, ?_⟩
  intro m hm e φ hf hz hn b hb
  have h := theorem_1_3_absolute_parameter π e.map e.projection_eq A hA m hm
    (fun q hq => ((connectedFibre_iff_pullback π q hq).mpr (hc q hq)).projective
      e.map e.projection_eq) hη
  obtain ⟨_, hμ⟩ := h.all_baseChanges
  exact ComplexFibre.changeEstimate (hμ φ hf hz hn b hb) h0 hη hf

end UniformSkoda.Intrinsic
