module

public import UniformSkoda.Intrinsic.Volume
public import UniformSkoda.Intrinsic.Estimate

/-!
# Yang Li, Theorem 1.3 on the original complex points

Formula (2) is intrinsic to the smooth punctured family with a trivial
absolute canonical bundle. The choice of sections of the ample line
bundle affects the metric and hence the Skoda constants. No choice of
power, sections, or embedding enters the definition of the measures.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open UniformSkoda.Punctured UniformSkoda.Polarization
open scoped ENNReal

namespace UniformSkoda.Punctured.ComplexFibre
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {Z : Scheme.{0}} (π : Z ⟶ (curve p).toScheme) (A : CurveChart s)

/-- The intrinsic measure (2) where it exists. Use zero outside the
region of interest to make the function total. -/
@[expose] def probability (n : ℕ) (t : ℂ) : Measure (ComplexFibre π (A.chart t)) := by
  classical
  exact if h : ∃ μ, CalabiYau π A n t μ then h.choose else 0

variable {π A} {n m d : ℕ} {t : ℂ}

theorem CalabiYau.unique {μ μ' : Measure (ComplexFibre π (A.chart t))}
    (h : CalabiYau π A n t μ) (h' : CalabiYau π A n t μ') : μ = μ' := by
  obtain ⟨η⟩ := h.2.1
  obtain ⟨ν, hv, _, _, hν⟩ := h.2.2 η
  obtain ⟨ν', hv', _, _, hν'⟩ := h'.2.2 η
  exact hν.symm.trans ((congrArg normalizedMeasure ((hv' ν).mp ((hv ν).mpr rfl))).trans hν')

theorem CalabiYau.eq_probability {μ : Measure (ComplexFibre π (A.chart t))}
    (h : CalabiYau π A n t μ) :
    μ = probability π A n t := by
  have he : ∃ μ, CalabiYau π A n t μ := ⟨μ, h⟩
  rw [probability, dite_eq_left he]
  exact h.unique he.choose_spec

/-- Without a generating form, the total definition falls back to zero.
In particular no probability can be selected by a vacuous universal test. -/
theorem probability_eq_zero_of_no_generator
    (hη : ¬ Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    probability π A n t = 0 := by
  have he : ¬ ∃ μ, CalabiYau π A n t μ := by
    rintro ⟨μ, hμ⟩
    exact hη hμ.2.1
  exact dite_eq_right he

variable {e : Z ⟶ Space ℂ d} {he : e ≫ projection ℂ d = complexBase π}
    [IsProper π] [IsImmersion e]

/-- Each fixed background metric works for the same intrinsic
probability measure. The constants are uniform in the small parameter,
the trivializing form, and the singular potential. -/
theorem Estimate.independent (h : Estimate e he A n m) (hs : p s = 0) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
      ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
        CalabiYau π A n t (probability π A n t) ∧
        ∀ u : ComplexFibre π (A.chart t) → EReal, Normalized e he m t u →
          (∫⁻ x, Skoda.exponentialWeight α (u x) ∂probability π A n t) ≤ ENNReal.ofReal C := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := h
  refine ⟨δ, α, C, hδ, hα, hC, ?_⟩
  intro t ht hδt
  obtain ⟨hA, hp, μ, hμ, hu⟩ := h t ht hδt
  have hv : CalabiYau π A n t μ :=
    (calabiYau_iff_probability e he hs hA (norm_pos_iff.mp ht)).mpr ((hμ μ).mpr rfl)
  rw [← hv.eq_probability]
  exact ⟨hA, hp, hv, hu⟩

end UniformSkoda.Punctured.ComplexFibre

namespace UniformSkoda.Intrinsic
attribute [local instance] MvPolynomial.gradedAlgebra
open UniformSkoda.Punctured.ComplexFibre

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {n : ℕ} (π : Z ⟶ (curve p).toScheme) [IsProper π]
    [SmoothOfRelativeDimension n π]

/-- Li §1, (1) and (2). For any given regular parameter, the measure
used in (1) depends on the family but not on its projective immersion. -/
theorem theorem_1_3_parameter [Algebra.Smooth ℂ R] {s : R} (A : CurveChart s)
    (hA : A.chart 0 = p) (hc : ∀ q, q ≠ p → ConnectedFibre π q)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1)))
    (m : ℕ) (hm : 0 < m) {d : ℕ} (e : Z ⟶ Space ℂ d) [IsImmersion e]
    (he : e ≫ projection ℂ d = complexBase π) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
      ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
        CalabiYau π A n t (probability π A n t) ∧
        ∀ u : ComplexFibre π (A.chart t) → EReal, ComplexFibre.Normalized e he m t u →
          (∫⁻ x, Skoda.exponentialWeight α (u x) ∂probability π A n t) ≤ ENNReal.ofReal C :=
  (theorem_1_3_intrinsic_parameter π e he A hA m hm hc hη).independent
    (hA ▸ A.parameter _ A.zero)

/-- Li, Theorem 1.3. Given the ample bundle on the original family
over the punctured curve, high powers admit systems of sections inducing
immersions. For each fixed such system, (1) holds for the intrinsic
probability measures (2) and all normalized singular potentials on the
original complex fibres. -/
theorem theorem_1_3
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    {ι : Type} {L : Bundle Z ι} (hL : L.Ample)
    (hc : ∀ q, q ≠ p → ConnectedFibre π q)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (L.Embedding (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ e : L.Embedding (complexBase π) m,
        ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
          ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
            CalabiYau π A n t (probability π A n t) ∧
            ∀ u : ComplexFibre π (A.chart t) → EReal,
              ComplexFibre.Normalized e.map e.projection_eq m t u →
              (∫⁻ x, Skoda.exponentialWeight α (u x) ∂probability π A n t) ≤ ENNReal.ofReal C := by
  obtain ⟨s, A, hA, hs, he, h⟩ := theorem_1_3_intrinsic π hL hc hη
  exact ⟨s, A, hA, hs, he, fun m hm e => (h m hm e).independent hs⟩

end UniformSkoda.Intrinsic
