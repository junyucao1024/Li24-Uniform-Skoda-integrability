module

public import UniformSkoda.Polarization.Statement
public import UniformSkoda.Examples.LineForm
public import UniformSkoda.Examples.LineFamily
public import UniformSkoda.Forms.FSPositive

/-!
# A complete test of the ample-bundle input of Theorem 1.3

On the identity family over the punctured affine line, all hypotheses,
including the absolute canonical generator, come from the original
scheme. Whatever tensor degree and projective coordinates are used,
the normalized measure is a point mass and the integral equals one.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme UniformSkoda.Punctured

namespace UniformSkoda.Examples.Line
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The differential of the coordinate restricted to the punctured line. -/
@[expose] def dT : GlobalGenerator (complexBase π) 1 :=
  Point.lineGenerator (affineBase π)

/-- This uses the ample-bundle theorem, with no immersion supplied. -/
theorem estimate :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (L.Embedding (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ e : L.Embedding (complexBase π) m,
        Estimate (polarizedGraph π e) A 0 m := by
  have := proper
  have := smooth
  have := smooth_base
  exact theorem_1_3_ample π ample connected ⟨dT⟩

variable {m : ℕ} (e : L.Embedding (complexBase π) m)
    {s : R} (A : CurveChart s) {t : ℂ}

/-- The sole point in the embedded fibre. -/
@[expose] def pt (t : ℂ) (ht : A.chart t ≠ p) : Projective.Point e.d :=
  ComplexFibre.toProjective e.map e.projection_eq (fibrePoint (A.chart t) ht)

theorem fibre_eq (ht : A.chart t ≠ p) :
    fibre (polarizedGraph π e) (A.chart t) = {pt e A t ht} :=
  (polarizedGraph_fibre π e _).trans (projectiveFibre_singleton e.map e.projection_eq _ ht)

/-- The class over which the conclusion quantifies is nonempty. -/
theorem admissible (hm : 0 < m) (ht : A.chart t ≠ p) (hl : 0 < logLength t) :
    Normalized (fibre (polarizedGraph π e) (A.chart t)) m t (fun _ => 0) := by
  apply Projective.normalized_zero _ hm hl
  rw [fibre_eq e A ht]
  exact singleton_nonempty _

theorem probability_dirac (ht : A.chart t ≠ p) {μ : Measure (Projective.Point e.d)}
    (hp : ProbabilityAt (polarizedGraph π e) A 0 t μ) :
    μ = Measure.dirac (pt e A t ht) := by
  have := hp.1
  have hf := hp.2.1
  rw [fibre_eq e A ht] at hf
  have heq : id =ᵐ[μ] (fun _ => pt e A t ht) := ae_iff.mpr hf
  have he : μ.map id = μ.map (fun _ => pt e A t ht) := Measure.map_congr heq
  rwa [Measure.map_id, Measure.map_const, measure_univ, one_smul] at he

theorem integral_eq_one (ht : A.chart t ≠ p) (α : ℝ) {u : Projective.Point e.d → EReal}
    (hu : Normalized (fibre (polarizedGraph π e) (A.chart t)) m t u) :
    (∫⁻ x in fibre (polarizedGraph π e) (A.chart t), Skoda.exponentialWeight α (u x)
      ∂Measure.dirac (pt e A t ht)) = 1 := by
  classical
  have he := hu.2.1
  rw [fibre_eq e A ht, image_singleton, sSup_singleton] at he
  rw [fibre_eq e A ht, setLIntegral_dirac]
  simp [he, Skoda.exponentialWeight]

/-- The value of the integral is independent of the positive exponent.
Every absolute generator gives the very same point mass. -/
theorem estimate_dirac :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      ∀ᶠ m : ℕ in atTop, Nonempty (L.Embedding (complexBase π) m) ∧
        ∀ e : L.Embedding (complexBase π) m, ∃ δ : ℝ, 0 < δ ∧
          ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → ∃ ht : A.chart t ≠ p,
            ProbabilityAt (polarizedGraph π e) A 0 t (Measure.dirac (pt e A t ht)) ∧
            ∀ α : ℝ, ∀ u, Normalized (fibre (polarizedGraph π e) (A.chart t)) m t u →
              (∫⁻ x in fibre (polarizedGraph π e) (A.chart t), Skoda.exponentialWeight α (u x)
                ∂Measure.dirac (pt e A t ht)) = 1 := by
  obtain ⟨s, A, hA, h0, he, h⟩ := estimate
  refine ⟨s, A, hA, h0, ?_⟩
  filter_upwards [he, eventually_gt_atTop 0] with m hm hm'
  refine ⟨hm, ?_⟩
  intro e
  obtain ⟨δ, _, _, hδ, _, _, hb⟩ := h m hm' e
  refine ⟨δ, hδ, ?_⟩
  intro t ht hsmall
  obtain ⟨_, hne, μ, hp, hs, hv, _⟩ := hb t ht hsmall
  have hμ : ProbabilityAt (polarizedGraph π e) A 0 t μ := ⟨hp, hs, hv⟩
  rw [probability_dirac e A hne hμ] at hμ
  exact ⟨hne, hμ, fun α _ => integral_eq_one e A hne α⟩

end UniformSkoda.Examples.Line
