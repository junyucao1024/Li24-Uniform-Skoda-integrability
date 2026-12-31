module

public import PshLines.GermPshLeviPositivity
public import UniformSkoda.Skoda.PlanarDecomposition

/-! # From genuine extended-real PSH to planar distributional subharmonicity

The input is the original `EReal`-valued PSH function. Finiteness of its true
extended L1 norm excludes an identically infinite potential; the proved PSH
integrability theorem then supplies a.e. finiteness before `toReal` is used.
The distributional positivity is obtained from the upstream theorem for PSH
germs, not assumed as an extra property of the representative.
-/

public section

noncomputable section

open MeasureTheory Filter Set Metric TopologicalSpace
open scoped Topology ENNReal ContDiff Distributions Laplacian
open OAI.SharpNodal OAI.SharpNodal.Profiles OAI.SharpNodal.Carleman

namespace Skoda

theorem complex_laplacian_eq_four_levi (f : ℂ → ℝ) (z : ℂ) :
    Δ f z = 4 * PshLines.leviForm f z 1 := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    PshLines.leviForm, PshLines.realHessian, smul_eq_mul, mul_one]
  ring

/-- Positivity for actual smooth compactly supported tests on a complex domain. -/
theorem psh_integral_toReal_mul_laplacian_nonneg
    {Ω : Opens ℂ} {u : ℂ → EReal}
    (hu : PshLines.PlurisubharmonicOn u Ω)
    (huL : LocallyIntegrableOn (fun z => (u z).toReal) Ω volume)
    (hfin : ∀ᵐ z ∂volume.restrict Ω, u z ≠ ⊤ ∧ u z ≠ ⊥)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ Ω) (hnφ : ∀ z, 0 ≤ φ z) :
    0 ≤ ∫ z, (u z).toReal * Δ φ z := by
  let test : 𝓓(Ω, ℝ) := ⟨φ, hφ, hcφ, hsφ⟩
  have hp := hu.hasNonnegativeDistributionalLevi_of_locallyIntegrable huL hfin
    (1 : ℂ) test hnφ
  rw [PshLines.distributionalLeviCLM_regularDistribution_apply] at hp
  have he : (fun z => (u z).toReal * Δ φ z) =
      (fun z => 4 * ((u z).toReal * PshLines.leviForm test z 1)) := by
    funext z
    rw [complex_laplacian_eq_four_levi]
    change (u z).toReal * (4 * PshLines.leviForm φ z 1) =
      4 * ((u z).toReal * PshLines.leviForm φ z 1)
    ring
  rw [he, integral_const_mul]
  positivity

/-- Finiteness of the true L1 norm rules out the identically negative-infinite case. -/
theorem exists_finite_point_of_true_L1 {u : ℂ → EReal} {R L : ℝ} (hR : 0 < R)
    (hL1 : (∫⁻ z in ball (0 : ℂ) R, (u z).abs) ≤ ENNReal.ofReal L) :
    ∃ z ∈ ball (0 : ℂ) R, u z ≠ ⊥ := by
  by_contra h
  push Not at h
  have he : (∫⁻ z in ball (0 : ℂ) R, (u z).abs) = ⊤ := by
    calc
      _ = ∫⁻ _z in ball (0 : ℂ) R, (⊤ : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        simp [h z hz]
      _ = ⊤ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.top_mul (measure_ball_pos volume 0 hR).ne'
  rw [he] at hL1
  exact (not_le_of_gt ENNReal.ofReal_lt_top) hL1

/-- True L1 control gives an integrable real density, its norm bound, and an
a.e. equality which retains the original extended-real potential. -/
theorem psh_true_L1_real_data {u : ℂ → EReal} {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hu : PshLines.PlurisubharmonicOn u (ball 0 R))
    (hL1 : (∫⁻ z in ball (0 : ℂ) R, (u z).abs) ≤ ENNReal.ofReal L) :
    IntegrableOn (fun z => (u z).toReal) (ball 0 R) volume ∧
      (∫ z in ball (0 : ℂ) R, ‖(u z).toReal‖) ≤ L ∧
      (∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R), u z ≠ ⊤ ∧ u z ≠ ⊥) ∧
      ((fun z => ((u z).toReal : EReal)) =ᵐ[volume.restrict (ball (0 : ℂ) R)] u) := by
  have hne := exists_finite_point_of_true_L1 hR hL1
  have hconn : IsPreconnected (ball (0 : ℂ) R) := (convex_ball (0 : ℂ) R).isPreconnected
  have hlocal := hu.locallyIntegrableOn_toReal volume hconn hne
  have hfin := hu.ae_finite volume hconn hne
  have heq : (fun z => ‖(u z).toReal‖ₑ) =ᵐ[volume.restrict (ball (0 : ℂ) R)]
      (fun z => (u z).abs) := by
    filter_upwards [hfin] with z hz
    rw [← EReal.coe_toReal hz.1 hz.2, EReal.abs_def, EReal.toReal_coe,
      Real.eNorm_eq_ofReal_abs]
  have hnorm : (∫⁻ z in ball (0 : ℂ) R, ‖(u z).toReal‖ₑ) ≤ ENNReal.ofReal L := by
    rwa [lintegral_congr_ae heq]
  have hi : IntegrableOn (fun z => (u z).toReal) (ball 0 R) volume :=
    ⟨hlocal.aestronglyMeasurable, hnorm.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_, hfin, hu.ae_coe_toReal volume hconn hne⟩
  rw [integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm).trans_eq
    (ENNReal.toReal_ofReal hL)

/-- The compactly localized real representative used by the planar Riesz theorem. -/
@[expose] def planarRealRepresentative (u : ℂ → EReal) (R : ℝ) : Plane → ℝ :=
  (ball (0 : Plane) R).indicator (fun x => (u (planeComplex x)).toReal)

theorem planarRealRepresentative_eq_comp (u : ℂ → EReal) (R : ℝ) :
    planarRealRepresentative u R =
      (fun z => (ball (0 : ℂ) R).indicator (fun z => (u z).toReal) z) ∘ planeComplex := by
  funext x
  simp only [planarRealRepresentative, Function.comp_apply]
  have hx : x ∈ ball (0 : Plane) R ↔ planeComplex x ∈ ball (0 : ℂ) R := by
    simp [mem_ball, dist_zero_right]
  by_cases h : x ∈ ball (0 : Plane) R
  · simp [h, hx.mp h]
  · have h' : planeComplex x ∉ ball (0 : ℂ) R := fun h' => h (hx.mpr h')
    simp [h, h']

/-- The singular PSH function supplies the positivity assumption required by
the genuine planar Riesz decomposition. -/
theorem planarRealRepresentative_distributionSubharmonic
    {u : ℂ → EReal} {R : ℝ} (hR : 6 ≤ R)
    (hu : PshLines.PlurisubharmonicOn u (ball 0 R))
    (huL : LocallyIntegrableOn (fun z => (u z).toReal) (ball 0 R) volume)
    (hfin : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) R), u z ≠ ⊤ ∧ u z ≠ ⊥) :
    PlanarDistributionSubharmonic (planarRealRepresentative u R) := by
  intro ψ hψ hcψ hsψ hnψ
  let φ : ℂ → ℝ := ψ ∘ planeComplex.symm
  have hφ : ContDiff ℝ ∞ φ :=
    hψ.comp planeComplex.symm.toContinuousLinearEquiv.contDiff
  have hcφ : HasCompactSupport φ := hcψ.comp_homeomorph planeComplex.symm.toHomeomorph
  have hsφ : tsupport φ ⊆ ball (0 : ℂ) R := by
    intro z hz
    have hz' : planeComplex.symm z ∈ tsupport ψ :=
      tsupport_comp_subset_preimage ψ planeComplex.symm.continuous hz
    have hz6 := hsψ hz'
    have hnorm : ‖z‖ < 6 := by simpa [mem_ball, dist_zero_right] using hz6
    simpa [mem_ball, dist_zero_right] using hnorm.trans_le hR
  have hp := psh_integral_toReal_mul_laplacian_nonneg
    (Ω := ⟨ball 0 R, isOpen_ball⟩) hu huL hfin hφ hcφ hsφ (fun z => hnψ _)
  have hD (x : Plane) : Δ φ (planeComplex x) = euclideanLaplacian ψ x := by
    have he : φ ∘ planeComplex = ψ := by funext y; simp [φ]
    rw [← plane_laplacian_comp_complex hφ, he]
  have heq : (∫ x, (u (planeComplex x)).toReal * euclideanLaplacian ψ x) =
      ∫ z, (u z).toReal * Δ φ z := by
    simp_rw [← hD]
    exact planeComplex.measurePreserving.integral_comp
      planeComplex.toHomeomorph.measurableEmbedding
      (fun z : ℂ => (u z).toReal * Δ φ z)
  have hind : (fun x => planarRealRepresentative u R x * euclideanLaplacian ψ x) =
      (fun x => (u (planeComplex x)).toReal * euclideanLaplacian ψ x) :=
    indicator_mul_laplacian (hsψ.trans (ball_subset_ball hR))
  rw [hind, heq]
  exact hp

/-- A true L1 bound for a PSH potential yields all analytic hypotheses of the
planar theorem, with the same bound on the real representative. -/
theorem planarRealRepresentative_data
    {u : ℂ → EReal} {R L : ℝ} (hR : 6 ≤ R) (hL : 0 ≤ L)
    (hu : PshLines.PlurisubharmonicOn u (ball 0 R))
    (hL1 : (∫⁻ z in ball (0 : ℂ) R, (u z).abs) ≤ ENNReal.ofReal L) :
    Integrable (planarRealRepresentative u R) ∧
      (∫ x, ‖planarRealRepresentative u R x‖) ≤ L ∧
      PlanarDistributionSubharmonic (planarRealRepresentative u R) := by
  obtain ⟨hi, hnorm, hfin, _⟩ := psh_true_L1_real_data (by linarith : 0 < R) hL hu hL1
  have hcut := hi.integrable_indicator measurableSet_ball
  have hw : Integrable (planarRealRepresentative u R) := by
    rw [planarRealRepresentative_eq_comp]
    exact planeComplex.measurePreserving.integrable_comp_of_integrable hcut
  refine ⟨hw, ?_, planarRealRepresentative_distributionSubharmonic hR hu
    hi.locallyIntegrableOn hfin⟩
  calc
    (∫ x, ‖planarRealRepresentative u R x‖) =
        ∫ z, ‖(ball (0 : ℂ) R).indicator (fun z => (u z).toReal) z‖ := by
      rw [planarRealRepresentative_eq_comp]
      exact planeComplex.measurePreserving.integral_comp
        planeComplex.toHomeomorph.measurableEmbedding
        (fun z : ℂ => ‖(ball (0 : ℂ) R).indicator (fun z => (u z).toReal) z‖)
    _ = ∫ z in ball (0 : ℂ) R, ‖(u z).toReal‖ := by
      simp_rw [norm_indicator_eq_indicator_norm]
      exact integral_indicator measurableSet_ball
    _ ≤ L := hnorm

end Skoda
