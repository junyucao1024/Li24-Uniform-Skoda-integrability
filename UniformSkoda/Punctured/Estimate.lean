module

public import UniformSkoda.Punctured.Volume

/-!
# Li's Theorem 1.3 on the whole punctured base

Let `S = Spec R` be a smooth affine complex curve with marked point `p`.
The given family is projective over the complement of that one point.
Use the relative projective embedding specified by the sections of
the chosen power of the polarization. The global canonical generator
is given on the original total space. Neither the choice of the
parameter nor the restriction to a principal open enters these inputs.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set MeasureTheory
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {d n : ℕ} {Z : Scheme.{0}} (f : Z ⟶ (ambient p d).toScheme)

/-- Li's bound for the normalized Calabi–Yau measure. The measure,
fibres, test functions and generating sections refer to the original
scheme. The constants precede the base point and every potential. -/
@[expose] def Estimate (A : CurveChart s) (n m : ℕ) : Prop :=
  ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
    ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
    ∃ μ : Measure (Point d), IsProbabilityMeasure μ ∧ μ (fibre f (A.chart t))ᶜ = 0 ∧
      (∀ η : GlobalGenerator (toComplex f) (n + 1), ∃ ν : Measure (ℂ × Point d),
        (∀ ν', VolumeAt f A η t ν' ↔ ν' = ν) ∧
        0 < ν univ ∧ ν univ < ⊤ ∧ Paper.projectVolume ν = μ) ∧
      ∀ u : Point d → EReal, Normalized (fibre f (A.chart t)) m t u →
        (∫⁻ x in fibre f (A.chart t), Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C

variable [IsClosedImmersion f]

/-- Return from the principal open of a parameter to the punctured
curve, preserving the graph characterization of every generating form. -/
theorem of_principal_open {m : ℕ} (A : CurveChart s) (hs : p s = 0)
    (hest : ProjectiveScheme.Estimate (embedPart f hs) A n m) :
    Estimate f A n m := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := hest
  refine ⟨δ, α, C, hδ, hα, hC, ?_⟩
  intro t ht ht'
  have hn : t ≠ 0 := norm_pos_iff.mp ht
  obtain ⟨hU, q, μ, hq, hp, hsupp, hv, hu⟩ := h t ht ht'
  have hqa : q = A.away t := (Paper.above_iff A hU hn q).mp ((hq q).mpr rfl)
  subst q
  have hf : ProjectiveScheme.fibre (embedPart f hs) (A.away t) = fibre f (A.chart t) :=
    fibre_at hs f hU hn
  rw [hf] at hsupp hu
  have hne : A.chart t ≠ p := by
    rw [← A.restrict_away t hU hn]
    exact away_ne_marked _ hs
  refine ⟨hU, hne, μ, hp, hsupp, ?_, hu⟩
  intro η
  obtain ⟨ν, heq, hpos, hfin, hν⟩ := hv (restrictGenerator f hs η)
  exact ⟨ν, fun ν' => (volumeAt_iff f A η hs hU hn ν').trans (heq ν'), hpos, hfin, hν⟩

/-- For any choice of regular local parameter centred at the marked point. -/
theorem theorem_1_3_parameter [Algebra.Smooth ℂ R] [SmoothOfRelativeDimension n (family f)]
    (A : CurveChart s) (hA : A.chart 0 = p) (m : ℕ) (hm : 0 < m)
    (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) : Estimate f A n m := by
  have hs : p s = 0 := by rw [← hA]; exact A.parameter _ A.zero
  have hdim : SmoothOfRelativeDimension n (structureMap (embedPart f hs)) :=
    embedPart_smooth f hs
  have hco (q : ComplexPoint (Localization.Away s)) :
      IsConnected (ProjectiveScheme.fibre (embedPart f hs) q) := by
    rw [embedPart, fibre_intoAmbient]
    exact hc _ (away_ne_marked q hs)
  exact of_principal_open f A hs (ProjectiveScheme.theorem_1_3
    (embedPart f hs) A m hm hco (he.map (restrictGenerator f hs)))

/-- Theorem 1.3. Start with a projective family over the complement
of a single marked point on a smooth affine complex curve. The power
`m` specifies the Fubini–Study convention for the given embedding.
All global generating forms yield the same probability measure. -/
theorem theorem_1_3
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n (family f)]
    (m : ℕ) (hm : 0 < m) (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧ Estimate f A n m := by
  obtain ⟨hs, hr⟩ := smooth_dimension_of_spec (n := 1) (T := ℂ) (B := R) inferInstance
  obtain ⟨s, A, hA, h0⟩ := CurveChart.exists_of_smooth p (hr p.prime)
  exact ⟨s, A, hA, h0, theorem_1_3_parameter f A hA m hm hc he⟩

end UniformSkoda.Punctured
