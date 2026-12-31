module

public import UniformSkoda.Torus.Angles
public import UniformSkoda.Polar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-!
# Torus averages on a logarithmic box

The convention for the projection is `exp (-ζ)`, so the argument equals
the negative imaginary part of the logarithmic coordinate. Lebesgue
measure on one angular period has mass `2π`. The transverse ball can be
closed without changing the integral, including in dimension zero.
-/

public section
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace UniformSkoda.Torus

variable {p q : ℕ}

private def combine (x : (Fin p → ℝ) × (Fin p → ℝ)) : Fin p → ℂ :=
  fun i => ⟨x.1 i, x.2 i⟩

private theorem preserving_combine (p : ℕ) :
    MeasurePreserving (combine (p := p)) := by
  have h : MeasurePreserving (fun z : Fin p → ℝ × ℝ =>
      fun i => Complex.measurableEquivRealProd.symm (z i)) :=
    volume_preserving_pi fun _ => Complex.volume_preserving_equiv_real_prod.symm _
  exact h.comp (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin p)).symm

private def rectangle (p : ℕ) : Set (Fin p → ℂ) :=
  {z | ∀ i, |(z i).re| ≤ 1 ∧ |(z i).im| ≤ Real.pi}

private theorem measurableSet_rectangle (p : ℕ) : MeasurableSet (rectangle p) := by
  rw [rectangle, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  rw [Set.ofPred_and]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const)

private theorem preimage_rectangle (p : ℕ) :
    combine ⁻¹' rectangle p =
      closedBall (0 : Fin p → ℝ) 1 ×ˢ closedBall (0 : Fin p → ℝ) Real.pi := by
  ext x
  simp only [mem_preimage, rectangle, mem_ofPred_eq, combine, forall_and, mem_prod,
    mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one,
    pi_norm_le_iff_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]

private theorem integral_rectangle {f : (Fin p → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in rectangle p, f z) =
      ∫⁻ a in closedBall (0 : Fin p → ℝ) 1,
        ∫⁻ b in closedBall (0 : Fin p → ℝ) Real.pi, f (combine (a, b)) := by
  rw [← (preserving_combine p).setLIntegral_comp_preimage (measurableSet_rectangle p) hf,
    preimage_rectangle, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod _ (hf.comp (preserving_combine p).measurable).aemeasurable

private theorem transverse_ae (q : ℕ) :
    closedBall (0 : Fin q → ℂ) (1 / 4) =ᵐ[volume] ball 0 (1 / 4) := by
  rw [ae_eq_set, closedBall_sdiff_ball, sdiff_eq_empty.mpr ball_subset_closedBall]
  exact ⟨Measure.addHaar_sphere_of_ne_zero volume _ (by norm_num), measure_empty⟩

private theorem preserving_wrap_neg (p : ℕ) :
    MeasurePreserving (fun b : Fin p → ℝ => wrap (-b))
      (volume.restrict (closedBall 0 Real.pi)) volume := by
  have hn : MeasurePreserving (Neg.neg : (Fin p → ℝ) → Fin p → ℝ)
      (volume.restrict (closedBall 0 Real.pi)) (volume.restrict (closedBall 0 Real.pi)) := by
    have he : (Neg.neg : (Fin p → ℝ) → Fin p → ℝ) ⁻¹' closedBall 0 Real.pi =
        closedBall 0 Real.pi := by ext x; simp
    have hp := (Measure.measurePreserving_neg (volume : Measure (Fin p → ℝ))).restrict_preimage
      (s := closedBall 0 Real.pi) measurableSet_closedBall
    rwa [he] at hp
  refine MeasurePreserving.comp (g := wrap) ?_ hn
  rw [closedBall_pi _ Real.pi_pos.le, volume_pi, Measure.restrict_pi_pi, volume_pi]
  refine measurePreserving_pi _ _ fun i => ?_
  rw [Pi.zero_apply, Real.closedBall_eq_Icc, zero_sub, zero_add,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)


private theorem integral_coordinates {g : LogSpace p q → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z in logBox p q, g z) =
      ∫⁻ a in closedBall (0 : Fin p → ℝ) 1,
        ∫⁻ w in ball (0 : Fin q → ℂ) (1 / 4),
          ∫⁻ b in closedBall (0 : Fin p → ℝ) Real.pi, g (combine (a, b), w) := by
  have he : logBox p q = rectangle p ×ˢ closedBall (0 : Fin q → ℂ) (1 / 4) := by
    ext z
    simp only [logBox, rectangle, mem_ofPred_eq, mem_prod, mem_closedBall_zero_iff]
  rw [he, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_congr_set (transverse_ae q), lintegral_prod g hg.aemeasurable,
    integral_rectangle (Measurable.lintegral_prod_right' hg)]
  refine lintegral_congr fun a => ?_
  apply lintegral_lintegral_swap
  apply Measurable.aemeasurable
  exact hg.comp (((preserving_combine p).measurable.comp
    (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)

private theorem point_eq_polar (r a b : Fin p → ℝ) (w : Fin q → ℂ) :
    point (-(r + a)) w (wrap (-b)) =
      polarProjection (shift q r + (combine (a, b), w)) := by
  rw [point_wrap]
  apply Prod.ext
  · funext i
    apply congrArg Complex.exp
    apply Complex.ext <;> simp [shift, combine]
  · simp [polarProjection, shift]

/-- Integration in the real logarithms, transverse ball and normalized
angles agrees with ordinary complex volume in the translated box, divided
by the volume of the angular period. The integrand may be infinite. -/
theorem integral_box (r : Fin p → ℝ) {f : LogSpace p q → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a in closedBall (0 : Fin p → ℝ) 1,
      ∫⁻ w in ball (0 : Fin q → ℂ) (1 / 4),
        ∫⁻ b, f (point (-(r + a)) w b) ∂angular p) =
      (ENNReal.ofReal (2 * Real.pi) ^ p)⁻¹ *
        ∫⁻ z in logBox p q, f (polarProjection (shift q r + z)) := by
  have hc : (ENNReal.ofReal (2 * Real.pi) ^ p)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (by positivity)
  have hg : Measurable (fun z => f (polarProjection (shift q r + z))) :=
    hf.comp (continuous_polarProjection.comp (continuous_const.add continuous_id)).measurable
  rw [integral_coordinates hg, ← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun a => ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun w => ?_
  have hm : Measurable (fun b => f (point (-(r + a)) w b)) :=
    hf.comp (continuous_point _ _).measurable
  rw [angular, lintegral_smul_measure, smul_eq_mul,
    ← (preserving_wrap_neg p).lintegral_comp hm]
  simp only [point_eq_polar]

end UniformSkoda.Torus
