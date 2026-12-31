module

public import UniformSkoda.Skoda.PlanarSkoda
public import UniformSkoda.Skoda.PshDistributionBridge
public import UniformSkoda.Skoda.Statement
public import PshLines.FirstPass.PshDiscLocalGlobal

/-!
# Classical planar Skoda for extended-real PSH potentials

Both the L1 hypothesis and the exponential conclusion retain the original
extended-real values. The passage to the real density is justified by proved
almost-everywhere finiteness, and is reversed in the final integral.
-/

public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal
open OAI.SharpNodal OAI.SharpNodal.Profiles

namespace Skoda

lemma ereal_abs_le_deficit_add {t : EReal} {C : ℝ} (hC : 0 ≤ C)
    (ht : t ≤ (C : EReal)) :
    t.abs ≤ ((C : EReal) - t).toENNReal + ENNReal.ofReal C := by
  by_cases hb : t = ⊥
  · simp [hb]
  have ht' : t ≠ ⊤ := (ht.trans_lt (EReal.coe_lt_top C)).ne
  rw [← EReal.coe_toReal ht' hb] at ht ⊢
  have hreal : t.toReal ≤ C := EReal.coe_le_coe_iff.mp ht
  rw [EReal.abs_def, ← EReal.coe_sub, EReal.real_coe_toENNReal,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hreal) hC]
  apply ENNReal.ofReal_le_ofReal
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A finite lower bound at the center and an upper bound on the ball imply
a bound for the true extended L1 norm, including negative-infinite values. -/
theorem planar_true_L1_of_center {u : ℂ → EReal} {C H : ℝ}
    (hu : PshLines.DiscPshOn u (ball 0 6)) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hupper : ∀ z ∈ ball (0 : ℂ) 6, u z ≤ (C : EReal))
    (hcenter : ((-H : ℝ) : EReal) ≤ u 0) :
    (∫⁻ z in ball (0 : ℂ) 6, (u z).abs) ≤
      ENNReal.ofReal (volume.real (ball (0 : ℂ) 6) * (2 * C + H)) := by
  have hmean := hu.ball_deficit_le volume 0 6 C Subset.rfl hupper
  have hcenter' : ((C : EReal) - u 0).toENNReal ≤ ENNReal.ofReal (C + H) := by
    have hs := EReal.sub_le_sub (le_rfl : (C : EReal) ≤ C) hcenter
    have he : (C : EReal) - ((-H : ℝ) : EReal) = ((C + H : ℝ) : EReal) := by
      rw [← EReal.coe_sub]
      congr 1
      ring
    exact (EReal.toENNReal_le_toENNReal (hs.trans_eq he)).trans_eq
      (EReal.real_coe_toENNReal _)
  have hdeficit := hmean.trans (mul_le_mul_right hcenter' (volume (ball (0 : ℂ) 6)))
  calc
    _ ≤ ∫⁻ z in ball (0 : ℂ) 6,
        (((C : EReal) - u z).toENNReal + ENNReal.ofReal C) :=
      setLIntegral_mono' measurableSet_ball (fun z hz => ereal_abs_le_deficit_add hC (hupper z hz))
    _ = (∫⁻ z in ball (0 : ℂ) 6, ((C : EReal) - u z).toENNReal) +
        ENNReal.ofReal C * volume (ball (0 : ℂ) 6) := by
      rw [lintegral_add_left' (hu.aemeasurable_deficit_restrict
        measurableSet_ball Subset.rfl C volume), lintegral_const, Measure.restrict_apply_univ]
    _ ≤ volume (ball (0 : ℂ) 6) * ENNReal.ofReal (C + H) +
        ENNReal.ofReal C * volume (ball (0 : ℂ) 6) := add_le_add hdeficit le_rfl
    _ = ENNReal.ofReal (volume.real (ball (0 : ℂ) 6) * (2 * C + H)) := by
      rw [mul_comm (ENNReal.ofReal C), ← mul_add,
        ← ENNReal.ofReal_add (add_nonneg hC hH) hC]
      rw [Measure.real, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      congr 2
      ring

/-- The classical planar local L1-to-exponential bound, including poles. -/
theorem planar_psh_L1_exponential (L : ℝ) (hL : 0 < L) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ u : ℂ → EReal,
      PshLines.PlurisubharmonicOn u (ball 0 6) →
      (∫⁻ z in ball (0 : ℂ) 6, (u z).abs) ≤ ENNReal.ofReal L →
      (∫⁻ z in ball (0 : ℂ) 1, exponentialWeight α (u z)) ≤ ENNReal.ofReal C := by
  obtain ⟨α, C, hα, hC, hbound⟩ := planar_L1_exponential_of_bound L hL
  refine ⟨α, C, hα, hC, ?_⟩
  intro u hu hnorm
  obtain ⟨hw, hwL, hwsub⟩ := planarRealRepresentative_data (by norm_num : (6 : ℝ) ≤ 6)
    hL.le hu hnorm
  have hb := hbound (planarRealRepresentative u 6) hw hwL hwsub
  have heq := (psh_true_L1_real_data (by norm_num : (0 : ℝ) < 6) hL.le hu hnorm).2.2.2
  have heq1 := ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 6)) heq
  rw [lintegral_plane_ball_complex] at hb
  simp only [map_zero] at hb
  convert hb using 1
  apply lintegral_congr_ae
  filter_upwards [heq1, ae_restrict_mem measurableSet_ball] with z hz hball
  have hz6 : planeComplex.symm z ∈ ball (0 : Plane) 6 := by
    have hz' : ‖z‖ < 1 := by simpa using hball
    simpa only [mem_ball, dist_zero_right, planeComplex.symm.norm_map] using
      hz'.trans (by norm_num : (1 : ℝ) < 6)
  rw [← hz, exponentialWeight_coe]
  simp only [planarRealRepresentative, indicator_of_mem hz6, planeComplex.apply_symm_apply]

/-- Uniform line estimate from an upper bound and a finite center. This
disc-criterion form is also useful before invoking local-to-global PSH. -/
theorem planar_discPsh_exponential_of_center (C H : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ u : ℂ → EReal,
      PshLines.DiscPshOn u (ball 0 6) →
      (∀ z ∈ ball (0 : ℂ) 6, u z ≤ (C : EReal)) →
      (((-H : ℝ) : EReal) ≤ u 0) →
      (∫⁻ z in ball (0 : ℂ) 1, exponentialWeight α (u z)) ≤ ENNReal.ofReal A := by
  let L := volume.real (ball (0 : ℂ) 6) * (2 * C + H) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨α, A, hα, hA, hb⟩ := planar_psh_L1_exponential L hL
  refine ⟨α, A, hα, hA, ?_⟩
  intro u hu hupper hcenter
  apply hb u (hu.plurisubharmonicOn isOpen_ball)
  exact (planar_true_L1_of_center hu hC hH hupper hcenter).trans
    (ENNReal.ofReal_le_ofReal (by dsimp [L]; linarith))

/-- The finite-center estimate for the original ambient-germ definition of
PSH. The complete disc criterion is supplied by the proved local-to-global
theorem, rather than assumed as an extra property. -/
theorem planar_psh_exponential_of_center (C H : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ u : ℂ → EReal,
      PshLines.PlurisubharmonicOn u (ball 0 6) →
      (∀ z ∈ ball (0 : ℂ) 6, u z ≤ (C : EReal)) →
      (((-H : ℝ) : EReal) ≤ u 0) →
      (∫⁻ z in ball (0 : ℂ) 1, exponentialWeight α (u z)) ≤ ENNReal.ofReal A := by
  obtain ⟨α, A, hα, hA, hb⟩ := planar_discPsh_exponential_of_center C H hC hH
  exact ⟨α, A, hα, hA, fun u hu => hb u hu.discPshOn⟩

end Skoda
