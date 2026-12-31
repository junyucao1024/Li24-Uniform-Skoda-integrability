module

public import UniformSkoda.Direct.Intrinsic
public import UniformSkoda.OriginalMA

/-!
# Independent proofs of Theorems 1.3 and 1.4 by direct propagation

These statements use the same family, line bundle, normalization and
probability as the main theorems. They share the construction of the
graph, the comparison of measures and the final Monge–Ampère argument.
The uniform integral estimate comes from direct propagation.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Original

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MeasureTheory Filter Set
open Stacks.Ample
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Punctured UniformSkoda.Polarization
open UniformSkoda.Canonical UniformSkoda.Connected
open scoped ENNReal Topology UniformSkoda.Reduction.Projective

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {n : ℕ} (π : Z ⟶ (curve p).toScheme)
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n π] {L : Z.Modules} [IsInvertibleModule Z L]


/-- Theorem 1.3 by propagation on the reduced model. -/
theorem theorem_1_3_direct (hp : AlgebraicGeometry.IsProjective π) (hL : IsAmple Z L)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (SheafOfModules.unit Z.ringCatSheaf ≅
      (complexBase π).relativeDifferentialForms ((n + 1 : ℕ) : ℤ))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (Sheaf.Embedding L (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ e : Sheaf.Embedding L (complexBase π) m,
        ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
          ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
            EquationTwo π A n t (ComplexFibre.probability π A n t) ∧
            ∀ u : ComplexFibre π (A.chart t) → EReal,
              ComplexFibre.Normalized e.map e.projection_eq m t u →
              (∫⁻ x, Skoda.exponentialWeight α (u x) ∂ComplexFibre.probability π A n t) ≤
                ENNReal.ofReal C := by
  have := isProper_of_isProjective hp
  obtain ⟨hs, _⟩ := smooth_dimension_of_spec (n := 1) (T := ℂ) (B := R) inferInstance
  obtain ⟨⟨s, A, hA, h0⟩, he⟩ := Intrinsic.parameter_and_embeddings π hL
  refine ⟨s, A, hA, h0, he, ?_⟩
  intro m hm e
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := Intrinsic.theorem_1_3_parameter_direct π A hA
    (fun q hq => (connectedFibre_iff_pullback π q hq).mpr (hc q hq))
    ((canonical_trivial_iff π).mp hη) m hm e.map e.projection_eq
  refine ⟨δ, α, C, hδ, hα, hC, ?_⟩
  intro t ht hsmall
  obtain ⟨htA, htp, hprob, hu⟩ := h t ht hsmall
  exact ⟨htA, htp, (equationTwo_iff π A t _).mpr hprob, hu⟩

/-- Theorem 1.4 using the direct proof of Theorem 1.3. -/
theorem theorem_1_4_direct (hp : AlgebraicGeometry.IsProjective π) (hL : IsAmple Z L)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (SheafOfModules.unit Z.ringCatSheaf ≅
      (complexBase π).relativeDifferentialForms ((n + 1 : ℕ) : ℤ))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (Sheaf.Embedding L (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ e : Sheaf.Embedding L (complexBase π) m,
        ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
          t ∈ A.chart.source ∧ A.chart t ≠ p ∧
          EquationTwo π A n t (ComplexFibre.probability π A n t) ∧
          MongeAmpere.CalabiYauBound n (ComplexFibre.toProjective e.map e.projection_eq)
            m t (ComplexFibre.probability π A n t) C := by
  obtain ⟨s, A, hA, h0, he, h⟩ := theorem_1_3_direct π hp hL hc hη
  exact ⟨s, A, hA, h0, he, fun m hm e =>
    bound_for_embedding π hp hc A hA hm e (h m hm e)⟩

end UniformSkoda.Original
