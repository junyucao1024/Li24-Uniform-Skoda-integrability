module

public import UniformSkoda.Intrinsic.Measure
public import UniformSkoda.Intrinsic.Potential
public import UniformSkoda.Polarization

/-!
# Theorem 1.3 with functions and measures on the given complex fibre

The chosen sections supply the local Fubini–Study weights. Test singular
potentials along holomorphic discs of the original scheme. The measure
specified by (2) and the exponential integral both live on its fibre.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open UniformSkoda.Polarization
open scoped ENNReal

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {s : R} {d n m : ℕ}
    (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π) (A : CurveChart s)

namespace ComplexFibre

/-- Theorem 1.3 in the complex topology of the given family. A single
triple of positive constants works on every sufficiently small fibre.
The probability is characterized before quantifying over potentials. -/
@[expose] def Estimate (n m : ℕ) : Prop :=
  ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
    ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
    ∃ μ : Measure (ComplexFibre π (A.chart t)),
      (∀ μ', Probability e he A n t μ' ↔ μ' = μ) ∧
      ∀ u : ComplexFibre π (A.chart t) → EReal, Normalized e he m t u →
        (∫⁻ x, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C

end ComplexFibre

variable {e he A} [IsProper π] [IsImmersion e]

theorem Estimate.intrinsic (h : Estimate (graph π e he) A n m) (hs : p s = 0)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ComplexFibre.Estimate e he A n m := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := h
  refine ⟨δ, α, C, hδ, hα, hC, ?_⟩
  intro t ht hδt
  obtain ⟨htA, hp, μ, hμ, hnull, hv, hu⟩ := h t ht hδt
  have hn := norm_pos_iff.mp ht
  obtain ⟨ρ, hρ, heq⟩ := ComplexFibre.exists_probability (n := n) (e := e) (he := he)
    hs htA hn hη (μ := μ) ⟨hμ, hnull, hv⟩
  refine ⟨htA, hp, ρ, fun μ' => ⟨fun h' => h'.unique hρ, fun h' => h'.symm ▸ hρ⟩, ?_⟩
  intro u h
  obtain ⟨v, hv, rfl⟩ := h.exists_extension
  rw [fibre_graph] at hu
  have hj := ComplexFibre.measurableEmbedding_toProjective e he hs htA hn
  have hres : μ.restrict (projectiveFibre π e (A.chart t)) = μ := by
    rw [fibre_graph] at hnull
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)
  have hi := hu v hv
  rw [hres, ← heq, hj.lintegral_map] at hi
  exact hi

variable (π) (e) (he) [SmoothOfRelativeDimension n π]

/-- For any regular parameter and fixed immersion in complex projective
space, with positive integer giving the Fubini–Study normalization. -/
theorem theorem_1_3_intrinsic_parameter [Algebra.Smooth ℂ R]
    (A : CurveChart s) (hA : A.chart 0 = p) (m : ℕ) (hm : 0 < m)
    (hc : ∀ q, q ≠ p → ConnectedFibre π q)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ComplexFibre.Estimate e he A n m := by
  have hs : p s = 0 := hA ▸ A.parameter _ A.zero
  exact (theorem_1_3_absolute_parameter π e he A hA m hm
    (fun q hq => (hc q hq).projective e he) hη).intrinsic hs hη

variable {ι : Type} {L : Bundle Z ι}

/-- Li, Theorem 1.3, starting with the polarization alone. Choose
the base parameter before the power or sections. Sufficiently high
powers admit immersions. For every fixed system inducing an immersion,
the estimate holds on the complex points of the original fibres. -/
theorem theorem_1_3_intrinsic
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    (hL : L.Ample) (hc : ∀ q, q ≠ p → ConnectedFibre π q)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (L.Embedding (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ a : L.Embedding (complexBase π) m,
        ComplexFibre.Estimate a.map a.projection_eq A n m := by
  obtain ⟨s, A, hA, hs, h, hb⟩ := theorem_1_3_ample π hL hc hη
  exact ⟨s, A, hA, hs, h, fun m hm a => (hb m hm a).intrinsic hs hη⟩

end UniformSkoda.Punctured
