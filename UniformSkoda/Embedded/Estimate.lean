module

public import UniformSkoda.Embedded.Section
public import UniformSkoda.Paper.Generator

/-!
# Theorem 1.3 from the ideals of a projective embedding

We start from the affine coordinate rings of a closed family inside
projective space, after the embedding by a power of the polarization
in Li §1. The base is a marked smooth affine curve. The proof constructs
a simultaneous homogeneous presentation and identifies the graph
densities, without changing the rings of the affine opens, the complex
points, or the given trivializations.
-/

public section
noncomputable section

open Set Filter MeasureTheory KaehlerDifferential
open scoped Topology ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Embedded

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k n a b : ℕ}
    {J : Patches (Localization.Away s) d}

/-- Restrict a regular ambient polynomial to a normalized patch. -/
@[expose] def regularClass (J : Patches (Localization.Away s) d) (i : Fin d)
    (P : MvPolynomial (Fin d) R) : Ring J i :=
  Ideal.Quotient.mk (J i) (MvPolynomial.map (algebraMap R (Localization.Away s)) P)

/-- Coefficients of the given exterior form evaluated on the tangent
derivations of a projective parametrization. -/
@[expose] def HasCoefficient (A : CurveChart s) (η : Generator J (n + 1))
    (h : a + b + 1 = n + 1) (f : Ambient a b → ℂ × Point d) (w : Ambient a b)
    (c : ℂ) : Prop :=
  ∃ i : Fin d, (f w).2 ∈ patch i ∧
    ∃ (x : ComplexPoint (Ring J i)) (v : Fin (n + 1) → TangentDerivation x),
    (∀ P, x (regularClass J i P) = Paper.regularValue A i P (f w)) ∧
    (∀ P j, v j (regularClass J i P) =
      fderiv ℂ (Paper.regularValue A i P ∘ f) w (ambientBasis h j)) ∧
    evalDifferential x v (η.form i) = c

/-- The punctured locus on the original affine patches. -/
@[expose] def punctured (A : CurveChart s) (J : Patches (Localization.Away s) d) :
    Set (ℂ × Point d) :=
  {z | z.1 ∈ A.chart.source ∧ z.1 ≠ 0 ∧ ∃ q, Paper.Above A z.1 q ∧ z.2 ∈ fibre J q}

/-- Unnormalized volume of the relative form in (2). -/
@[expose] def VolumeAt (A : CurveChart s) (η : Generator J (n + 1))
    (t : ℂ) (q : ComplexPoint (Localization.Away s)) (ν : Measure (ℂ × Point d)) : Prop :=
  ν ({t} ×ˢ fibre J q)ᶜ = 0 ∧
  ∀ {a b : ℕ} (h : a + b + 1 = n + 1) (f : Ambient a b → ℂ × Point d)
    (V : Set (Ambient a b)) (g : Ambient a b → ℂ),
    IsOpen V → InjOn f V → (∀ w ∈ V, f w ∈ punctured A J ∧
      Paper.ProjectiveParam f w ∧ HasCoefficient A η h f w (g w)) →
    GraphDensityAt ν Prod.fst t f V g

theorem volumeAt_patchIdeal_iff (A : CurveChart s) (F : AlgebraicFamily s d k)
    (η : Generator (patchIdeal F.polynomial) (n + 1)) (t : ℂ)
    (q : ComplexPoint (Localization.Away s)) (ν : Measure (ℂ × Point d)) :
    VolumeAt A η t q ν ↔ Paper.VolumeAt A (generatorsEquiv F η) t q ν := by
  unfold VolumeAt punctured
  rw [fibre_patchIdeal F]
  rfl

/-- The constants work simultaneously for every generator, and the
probability measure belongs to the original embedded fibre. -/
@[expose] def Estimate (A : CurveChart s) (J : Patches (Localization.Away s) d)
    (n m : ℕ) : Prop :=
  ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
    ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧
    ∃ (q : ComplexPoint (Localization.Away s)) (μ : Measure (Point d)),
      (∀ q', Paper.Above A t q' ↔ q' = q) ∧ IsProbabilityMeasure μ ∧ μ (fibre J q)ᶜ = 0 ∧
      (∀ η : Generator J (n + 1), ∃ ν : Measure (ℂ × Point d),
        (∀ ν', VolumeAt A η t q ν' ↔ ν' = ν) ∧
        0 < ν univ ∧ ν univ < ⊤ ∧ Paper.projectVolume ν = μ) ∧
      ∀ u : Point d → EReal, Normalized (fibre J q) m t u →
        (∫⁻ x in fibre J q, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C

/-- Rewrite graph tests in the rings of the defining patches. -/
theorem estimate_of_family {m : ℕ} (A : CurveChart s) (F : AlgebraicFamily s d k)
    (hest : Paper.GeneratorEstimate A F n m) : Estimate A (patchIdeal F.polynomial) n m := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := hest
  refine ⟨δ, α, C, hδ, hα, hC, ?_⟩
  intro t ht ht'
  obtain ⟨hU, q, μ, hq, hp, hsupp, hv, hu⟩ := h t ht ht'
  rw [fibre_patchIdeal F]
  refine ⟨hU, q, μ, hq, hp, hsupp, ?_, hu⟩
  intro ξ
  obtain ⟨ν, heq, hpos, hfin, hν⟩ := hv (generatorsEquiv F ξ)
  exact ⟨ν, fun ν' => (volumeAt_patchIdeal_iff A F ξ t q ν').trans (heq ν'), hpos, hfin, hν⟩

variable [Algebra.Smooth ℂ R]

/-- Theorem 1.3 on an embedded family over the punctured base, presented
by compatible affine ideals. Smoothness and the rank are imposed on the
quotients by the given ideals. -/
theorem theorem_1_3 (A : CurveChart s) (J : Patches (Localization.Away s) d)
    (hJ : Compatible J) (m : ℕ) (hm : 0 < m)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (Ring J i))
    (hr : ∀ i (q : ComplexPoint (Ring J i)),
      Module.rankAtStalk Ω[Ring J i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (fibre J q)) (he : Nonempty (Generator J (n + 1))) :
    Estimate A J n m := by
  obtain ⟨k, F, rfl⟩ := exists_family hJ
  obtain ⟨η⟩ := he
  rw [fibre_patchIdeal F] at hc
  exact estimate_of_family A F (Paper.theorem_1_3_uniform_generator A F hs hr hc m hm
    ⟨generatorsEquiv F η⟩)

/-- At any marked point of a smooth affine curve the regular local
coordinate can be chosen before specifying the embedded family. -/
theorem theorem_1_3_at (p : ComplexPoint R)
    (hp : Module.rankAtStalk Ω[R⁄ℂ] p.prime = 1) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
    ∀ {d n : ℕ} (J : Patches (Localization.Away s) d), Compatible J →
      ∀ m : ℕ, 0 < m →
      (∀ i, Algebra.Smooth (Localization.Away s) (Ring J i)) →
      (∀ i (q : ComplexPoint (Ring J i)),
        Module.rankAtStalk Ω[Ring J i⁄Localization.Away s] q.prime = n) →
      (∀ q, IsConnected (fibre J q)) → Nonempty (Generator J (n + 1)) → Estimate A J n m := by
  obtain ⟨s, A, ha, hs⟩ := CurveChart.exists_of_smooth p hp
  exact ⟨s, A, ha, hs, fun J => theorem_1_3 A J⟩

end UniformSkoda.Embedded
