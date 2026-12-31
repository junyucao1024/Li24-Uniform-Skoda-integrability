module

public import UniformSkoda.Embedded.Localization
public import UniformSkoda.Embedded.Estimate

/-!
# Theorem 1.3 with canonical forms glued on principal opens

An embedded family over a punctured curve can be specified by its
ideals and local top forms. All compatibility conditions can be checked
in the localizations of the affine rings. The same probability measure
and constants then apply to every such family of top forms.
-/

public section
noncomputable section

open Set MeasureTheory KaehlerDifferential
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Embedded

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d n : ℕ}
    {J : Patches (Localization.Away s) d}

/-- Evaluate the volume of the given affine forms, retaining the forms
and changing only their proof of agreement on intersections. -/
abbrev LocalizedVolumeAt (A : CurveChart s) {hJ : Compatible J}
    (η : LocalizedGenerator hJ (n + 1)) (t : ℂ) (q : ComplexPoint (Localization.Away s))
    (ν : Measure (ℂ × Point d)) : Prop :=
  VolumeAt A (hJ.generatorEquiv (n + 1) η) t q ν

theorem localizedVolumeAt_patchIdeal_iff (A : CurveChart s) {k : ℕ} (F : AlgebraicFamily s d k)
    (η : LocalizedGenerator (compatible_patchIdeal F.polynomial F.degree F.homogeneous) (n + 1))
    (t : ℂ) (q : ComplexPoint (Localization.Away s)) (ν : Measure (ℂ × Point d)) :
    LocalizedVolumeAt A η t q ν ↔
      Paper.VolumeAt A (localizedTrivializationEquiv F (n + 1) η) t q ν :=
  volumeAt_patchIdeal_iff A F
    ((compatible_patchIdeal F.polynomial F.degree F.homogeneous).generatorEquiv (n + 1) η) t q ν

/-- The common normalized measure and exponential estimate for every
choice of local generators glued on the principal open intersections. -/
@[expose] def LocalizedEstimate (A : CurveChart s) (hJ : Compatible J) (n m : ℕ) : Prop :=
  ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
    ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧
    ∃ (q : ComplexPoint (Localization.Away s)) (μ : Measure (Point d)),
      (∀ q', Paper.Above A t q' ↔ q' = q) ∧ IsProbabilityMeasure μ ∧ μ (fibre J q)ᶜ = 0 ∧
      (∀ η : LocalizedGenerator hJ (n + 1), ∃ ν : Measure (ℂ × Point d),
        (∀ ν', LocalizedVolumeAt A η t q ν' ↔ ν' = ν) ∧
        0 < ν univ ∧ ν univ < ⊤ ∧ Paper.projectVolume ν = μ) ∧
      ∀ u : Point d → EReal, Normalized (fibre J q) m t u →
        (∫⁻ x in fibre J q, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C

theorem localizedEstimate_iff (A : CurveChart s) (hJ : Compatible J) (n m : ℕ) :
    LocalizedEstimate A hJ n m ↔ Estimate A J n m := by
  simp only [Estimate, LocalizedEstimate, LocalizedVolumeAt,
    (hJ.generatorEquiv (n + 1)).surjective.forall]

variable [Algebra.Smooth ℂ R]

/-- Theorem 1.3 with the top forms supplied directly on the affine
patches and their restrictions compared in the localizations. -/
theorem theorem_1_3_localized (A : CurveChart s) (J : Patches (Localization.Away s) d)
    (hJ : Compatible J) (m : ℕ) (hm : 0 < m)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (Ring J i))
    (hr : ∀ i (q : ComplexPoint (Ring J i)),
      Module.rankAtStalk Ω[Ring J i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (fibre J q)) (he : Nonempty (LocalizedGenerator hJ (n + 1))) :
    LocalizedEstimate A hJ n m :=
  (localizedEstimate_iff A hJ n m).mpr
    (theorem_1_3 A J hJ m hm hs hr hc ((hJ.nonempty_generator_iff (n + 1)).mpr he))

/-- Choose the regular parameter at the marked point uniformly for all
embedded families and all choices of compatible affine top forms. -/
theorem theorem_1_3_at_localized (p : ComplexPoint R)
    (hp : Module.rankAtStalk Ω[R⁄ℂ] p.prime = 1) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
    ∀ {d n : ℕ} (J : Patches (Localization.Away s) d) (hJ : Compatible J),
      ∀ m : ℕ, 0 < m →
      (∀ i, Algebra.Smooth (Localization.Away s) (Ring J i)) →
      (∀ i (q : ComplexPoint (Ring J i)),
        Module.rankAtStalk Ω[Ring J i⁄Localization.Away s] q.prime = n) →
      (∀ q, IsConnected (fibre J q)) → Nonempty (LocalizedGenerator hJ (n + 1)) →
        LocalizedEstimate A hJ n m := by
  obtain ⟨s, A, ha, hs⟩ := CurveChart.exists_of_smooth p hp
  exact ⟨s, A, ha, hs, fun J => theorem_1_3_localized A J⟩

end UniformSkoda.Embedded
