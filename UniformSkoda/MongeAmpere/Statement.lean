module

public import UniformSkoda.MongeAmpere.Family
public import UniformSkoda.MongeAmpere.Image

/-!
# Li Theorem 1.4 for the projective family

This is the Mathlib-facing interface. It characterizes the given
probability by the same graph formula used to state Theorem 1.3.
The weight, Hessian and Borel volume identity are specified directly
in holomorphic coordinates of each fibre.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology Set MeasureTheory
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {d n : ℕ} {Z : Scheme.{0}} (f : Z ⟶ (ambient p d).toScheme)

/-- Li (2) determines the probability on the actual projective
fibre. The normalized solutions have a common bound for small t. -/
@[expose] def Bound (A : CurveChart s) (n m : ℕ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
    t ∈ A.chart.source ∧ A.chart t ≠ p ∧
    ∃ μ : Measure (fibre f (A.chart t)), IsProbabilityMeasure μ ∧
      (∀ η : GlobalGenerator (toComplex f) (n + 1), ∃ ν : Measure (ℂ × Point d),
        (∀ ν', VolumeAt f A η t ν' ↔ ν' = ν) ∧ 0 < ν univ ∧ ν univ < ⊤ ∧
          Paper.projectVolume ν = μ.map Subtype.val) ∧
      MongeAmpere.BoundedSolution n Subtype.val m t μ C

variable [IsClosedImmersion f]

theorem Estimate.bound [Algebra.Smooth ℂ R] [SmoothOfRelativeDimension n (family f)]
    {A : CurveChart s} (hA : A.chart 0 = p) {m : ℕ} (hm : 0 < m)
    (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) (h : Estimate f A n m) :
    Bound f A n m := by
  obtain ⟨δ, α, B, hδ, hα, hB, hu⟩ := h
  obtain ⟨r, hr, hreg⟩ := Metric.mem_nhdsWithin_iff.mp (eventually_regular (n := n) f A hA hc)
  obtain ⟨C, hC, hb⟩ := MongeAmpere.projective_uniform n hα hB
  refine ⟨min (min δ r) 1, C, lt_min (lt_min hδ hr) zero_lt_one, min_le_right _ _, hC, ?_⟩
  intro t ht hmin
  obtain ⟨hδr, ht1⟩ := lt_min_iff.mp hmin
  obtain ⟨htδ, htr⟩ := lt_min_iff.mp hδr
  obtain ⟨htA, htp, μ, hμ, hs, hv, hi⟩ := hu t ht htδ
  obtain ⟨hK, hag⟩ := hreg (a := t) ⟨mem_ball_zero_iff.mpr htr, norm_pos_iff.mp ht⟩
  obtain ⟨η⟩ := he
  obtain ⟨ν, hv', hp, hf, hν⟩ := hv η
  have ha : MongeAmpere.Regular n (fibre f (A.chart t)) μ := by
    rw [← hν]
    exact hag η ν ((hv' ν).mpr rfl) hp hf
  have hl : 0 < logLength t := neg_pos.mpr (Real.log_neg ht ht1)
  obtain ⟨ρ, hρ, heq, hMA⟩ := hb hK (hc _ htp) hμ hs ha hm hl hi
  refine ⟨htA, htp, ρ, hρ, ?_, hMA.1⟩
  intro η'
  obtain ⟨ν', hv'', hp', hf', hν'⟩ := hv η'
  exact ⟨ν', hv'', hp', hf', hν'.trans heq.symm⟩

/-- Li 1.4 for any chosen regular parameter. -/
theorem theorem_1_4_parameter [Algebra.Smooth ℂ R] [SmoothOfRelativeDimension n (family f)]
    (A : CurveChart s) (hA : A.chart 0 = p) (m : ℕ) (hm : 0 < m)
    (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) : Bound f A n m :=
  (theorem_1_3_parameter f A hA m hm hc he).bound f hA hm hc he

/-- Li 1.4 for a projective family over the punctured smooth curve. -/
theorem theorem_1_4
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n (family f)]
    (m : ℕ) (hm : 0 < m) (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧ Bound f A n m := by
  obtain ⟨hs, _⟩ := smooth_dimension_of_spec (n := 1) (T := ℂ) (B := R) inferInstance
  obtain ⟨s, A, hA, h0, h⟩ := theorem_1_3 f m hm hc he
  exact ⟨s, A, hA, h0, h.bound f hA hm hc he⟩

end UniformSkoda.Punctured
