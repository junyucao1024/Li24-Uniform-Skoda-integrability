module

public import UniformSkoda.Skoda.PlanarPsh
public import UniformSkoda.Skoda.LocalControl
public import UniformSkoda.Skoda.LineSlicing
public import UniformSkoda.Skoda.FiniteCover
public import UniformSkoda.Skoda.AffineLine
public import UniformSkoda.Skoda.MeasurableWeight

/-!
# The classical local Skoda estimate in every complex dimension

The constants are chosen before the potential. A true extended-real L¹
bound gives a uniform upper bound and finite good centers. The planar
logarithmic-potential theorem controls all complex lines through each good
center. Tonelli, scaling, and a fixed finite ball cover give the ambient
estimate. No regularization, desingularization, or Skoda axiom is assumed.
-/

public section

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace Skoda

/-- Classical local Skoda on the canonical Euclidean complex ball. Both
the normalization and conclusion retain the values at poles. -/
theorem classicalLocalSkoda (n : ℕ) : ClassicalLocalSkoda n := by
  classical
  let E := ComplexEuclidean n
  let C : ℝ := 1 / volume.real (ball (0 : E) (1 / 4))
  let H : ℝ := 2 / volume.real (ball (0 : E) (1 / 128))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨α, A, hα, hA, hplanar⟩ := planar_psh_exponential_of_center C H hC hH
  obtain ⟨D, hDpos, hDfin, hcover⟩ := exists_unitBall_lintegral_cover_bound
    (0 : E) (by norm_num : (0 : ℝ) < 1 / 128)
  let K : ℝ≥0∞ := volume (ball (0 : E) (1 / 32)) * ENNReal.ofReal A /
    volume slicingAnnulus
  have hKfin : K ≠ ⊤ := by
    exact ENNReal.div_ne_top
      (ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top)
      volume_slicingAnnulus_pos.ne'
  have hDKfin : D * K ≠ ⊤ := ENNReal.mul_ne_top hDfin.ne hKfin
  have hrealbound : D * K ≤ ENNReal.ofReal ((D * K).toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hDKfin]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨α, (D * K).toReal + 1, hα, by positivity, ?_⟩
  intro u hu hnorm
  let f : E → ℝ≥0∞ := (ball (0 : E) 2).indicator (fun x => exponentialWeight α (u x))
  have hf : Measurable f := measurable_ball_indicator_exponentialWeight hu α
  have hupper : ∀ a ∈ closedBall (0 : E) (3 / 2), u a ≤ (C : EReal) := by
    simpa only [ENNReal.toReal_one] using uniform_upper_on_closedBall volume hu.discPshOn
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (3 : ℝ) / 2 + 1 / 4 < 2)
      ENNReal.one_ne_top hnorm
  have hlocal : ∀ b ∈ closedBall (0 : E) 1,
      (∫⁻ x in ball b (1 / 128), f x) ≤ K := by
    intro b hb
    have hsmall : ball b (1 / 128) ⊆ ball (0 : E) 2 := small_ball_subset_two hb
    have hsmallnorm : (∫⁻ x in ball b (1 / 128), (u x).abs) ≤ 1 :=
      (lintegral_mono_set hsmall).trans hnorm
    obtain ⟨a, ha, hat, hab, halo, hahi⟩ := exists_good_center_on_ball volume b
      (by norm_num : (0 : ℝ) < 1 / 128) ENNReal.one_ne_top hsmallnorm
    have hacenter : ((-H : ℝ) : EReal) ≤ u a := by
      simpa only [ENNReal.toReal_one, one_add_one_eq_two] using halo.le
    have hslice : ∀ v ∈ ball (0 : E) (1 / 32),
        (∫⁻ z in ball (0 : ℂ) 1, f (a + z • v)) ≤ ENNReal.ofReal A := by
      intro v hv
      have hline := hplanar (fun z : ℂ => u (a + z • v))
        (psh_affine_line hu hb ha hv)
        (fun z hz => hupper _ (affine_line_mem_closedBall hb ha hv hz))
        (by simpa using hacenter)
      apply le_trans (lintegral_mono (fun z => ?_)) hline
      exact indicator_le_self _ _ _
    have hambient := ball_bound_of_complex_slices_div volume
      (hf.comp (continuous_const.add continuous_id).measurable)
      (by norm_num : (0 : ℝ) ≤ 1 / 32) hslice
    change (∫⁻ x in ball (0 : E) ((1 / 32) / 2), f (a + x)) ≤ K at hambient
    rw [PshLines.lintegral_ball_add] at hambient
    have hr : (1 / 32 : ℝ) / 2 = 1 / 64 := by norm_num
    rw [hr] at hambient
    exact (lintegral_mono_set (ball_subset_good_center_ball ha)).trans hambient
  have hglobal := (hcover volume f K hlocal).trans hrealbound
  have heq : (∫⁻ x in ball (0 : E) 1, f x) =
      ∫⁻ x in ball (0 : E) 1, exponentialWeight α (u x) :=
    lintegral_ball_indicator_exponentialWeight_eq
      (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) α volume
  exact heq ▸ hglobal

end Skoda
