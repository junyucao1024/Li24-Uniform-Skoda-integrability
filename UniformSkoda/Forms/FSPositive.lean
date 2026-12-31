module

public import UniformSkoda.Paper.Scaling
import PshLines.CircleSubmean
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Positivity of the Fubini–Study potential in the disc tests

Li §1, Theorem 1.3. Every nonempty projective set admits the zero
normalized test function. A norming functional for the homogeneous
lift at the disc centre reduces the mean inequality to the scalar
Jensen formula. The fixed coordinate equal to one also controls the
comparison at zeros of the scalar function on the boundary circle.
-/

public section
noncomputable section

open Set Metric MeasureTheory PshLines MeromorphicOn
open scoped ENNReal

namespace UniformSkoda

/-- Jensen’s formula gives the scalar logarithmic mean inequality. -/
theorem log_norm_submean {c : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall c |r|)) (hc : f c ≠ 0) :
    Real.log ‖f c‖ ≤ Real.circleAverage (fun z => Real.log ‖f z‖) c r := by
  rw [hf.circleAverage_log_norm hc]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro z
  by_cases hz : z ∈ closedBall c |r|
  · refine mul_nonneg (by exact_mod_cast hf.divisor_nonneg z) ?_
    by_cases he : c = z
    · simp [he]
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    rw [mem_closedBall, dist_eq_norm', abs_of_pos hr] at hz
    rw [← div_eq_mul_inv]
    exact Real.log_nonneg ((one_le_div hn).mpr hz)
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
    simp

/-- On a holomorphic vector-valued disc of norm at least one, the
logarithm of the norm has the ordinary real circle submean property. -/
theorem log_norm_le_circleAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set ℂ} (hU : IsOpen U) {w : ℂ → E} (hw : DifferentiableOn ℂ w U)
    (h₁ : ∀ z ∈ U, 1 ≤ ‖w z‖) {c : ℂ} {r : ℝ} (hr : 0 < r) (hd : closedBall c r ⊆ U) :
    Real.log ‖w c‖ ≤ Real.circleAverage (fun z => Real.log ‖w z‖) c r := by
  have hp (z : ℂ) (hz : z ∈ U) : 0 < ‖w z‖ := zero_lt_one.trans_le (h₁ z hz)
  have hc := hp c (hd (mem_closedBall_self hr.le))
  obtain ⟨F, hF, hFc⟩ := exists_dual_vector ℂ (w c) hc.ne'
  have hd' : closedBall c |r| ⊆ U := by rwa [abs_of_pos hr]
  have hf : AnalyticOnNhd ℂ (F ∘ w) (closedBall c |r|) :=
    (F.differentiable.comp_differentiableOn hw).analyticOnNhd hU |>.mono hd'
  have he : ‖(F ∘ w) c‖ = ‖w c‖ := by
    rw [Function.comp_apply, hFc, RCLike.norm_ofReal, abs_of_nonneg hc.le]
  have hn : (F ∘ w) c ≠ 0 := norm_pos_iff.mp (he.symm ▸ hc)
  calc
    _ = Real.log ‖(F ∘ w) c‖ := by rw [he]
    _ ≤ _ := log_norm_submean hr hf hn
    _ ≤ _ := by
      have hs : sphere c |r| ⊆ U := sphere_subset_closedBall.trans hd'
      have hcont : ContinuousOn (fun z => Real.log ‖w z‖) U :=
        hw.continuousOn.norm.log fun z hz => (hp z hz).ne'
      refine Real.circleAverage_mono
        ((hf.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm)
        (hcont.mono hs).circleIntegrable' ?_
      intro z hz
      by_cases h : (F ∘ w) z = 0
      · rw [h, norm_zero, Real.log_zero]
        exact Real.log_nonneg (h₁ z (hs hz))
      · refine Real.log_le_log (norm_pos_iff.mpr h) ?_
        simpa only [Function.comp_apply, hF, one_mul] using F.le_opNorm (w z)

private theorem circleSubmeanOn_of_average {U : Set ℂ} {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ U)
    (hmean : ∀ c : ℂ, ∀ r : ℝ, 0 < r → closedBall c r ⊆ U →
      φ c ≤ Real.circleAverage φ c r) :
    CircleSubmeanOn (fun z => (φ z : EReal)) U := by
  intro c r hr hd C hC
  have hmap (θ : ℝ) : c + circleMap 0 r θ • (1 : ℂ) = circleMap c r θ := by
    simp [circleMap]
  have hcont : Continuous (fun θ => φ (c + circleMap 0 r θ • (1 : ℂ))) := by
    simp_rw [hmap]
    exact hφ.comp_continuous (continuous_circleMap c r)
      fun θ => hd (circleMap_mem_closedBall c hr.le θ)
  have hup (θ : ℝ) : φ (c + circleMap 0 r θ • (1 : ℂ)) ≤ C := by
    rw [hmap]
    exact EReal.coe_le_coe_iff.mp (hC _ (circleMap_mem_closedBall c hr.le θ))
  have hm : φ c ≤ Real.circleAverage (fun z : ℂ => φ (c + z • (1 : ℂ))) 0 r := by
    simpa [Real.circleAverage, circleMap] using hmean c r hr hd
  have h := (circleDeficit_coe_le_iff c 1 r C (hcont.intervalIntegrable _ _) hup
    (EReal.coe_le_coe_iff.mp (hC _ (mem_closedBall_self hr.le)))).mpr hm
  simpa [circleDeficit, circleMap] using h

variable {I : Type*} [Fintype I] {U : Set ℂ} {v : ℂ → I → ℂ} {m : ℕ} {b : ℝ}

/-- The Fubini–Study potential on a normalized holomorphic lift satisfies
the disc tests for every nonnegative coefficient. -/
theorem circleSubmeanOn_scaled_fsPotential (hU : IsOpen U) (hv : DifferentiableOn ℂ v U)
    (i : I) (hi : ∀ z ∈ U, v z i = 1) (hm : 0 < m) (hb : 0 ≤ b) :
    CircleSubmeanOn (fun z => ((b * fsPotential m (v z) : ℝ) : EReal)) U := by
  let w := (EuclideanSpace.equiv I ℂ).symm ∘ v
  have hw : DifferentiableOn ℂ w U :=
    (EuclideanSpace.equiv I ℂ).symm.differentiable.comp_differentiableOn hv
  have h₁ (z : ℂ) (hz : z ∈ U) : 1 ≤ ‖w z‖ := by
    have h : ‖v z i‖ ≤ ‖w z‖ := PiLp.norm_apply_le (w z) i
    rwa [hi z hz, norm_one] at h
  have hn (z : ℂ) (hz : z ∈ U) : v z ≠ 0 := by
    intro h
    have h' := hi z hz
    rw [h, Pi.zero_apply] at h'
    exact zero_ne_one h'
  apply circleSubmeanOn_of_average
    (continuousOn_const.mul (continuousOn_fsPotential hv.continuousOn hn m))
  intro c r hr hd
  let l := fun z => Real.log ‖w z‖
  let a := b * 2 / (m : ℝ)
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hb (by norm_num)) (Nat.cast_pos.mpr hm).le
  have he : (fun z => b * fsPotential m (v z)) = a • l := by
    funext z
    have hmass : sectionMass (v z) = ‖w z‖ ^ 2 := (EuclideanSpace.norm_sq_eq (w z)).symm
    rw [fsPotential, hmass, Real.log_pow, Nat.cast_ofNat, Pi.smul_apply, smul_eq_mul]
    dsimp [l, a]
    ring
  change (fun z => b * fsPotential m (v z)) c ≤ Real.circleAverage (fun z => b * fsPotential m (v z)) c r
  rw [he, Real.circleAverage_smul]
  exact mul_le_mul_of_nonneg_left (log_norm_le_circleAverage hU hw h₁ hr hd) ha

/-- The unscaled Fubini–Study potential passes the circle tests. -/
theorem circleSubmeanOn_fsPotential (hU : IsOpen U) (hv : DifferentiableOn ℂ v U)
    (i : I) (hi : ∀ z ∈ U, v z i = 1) (hm : 0 < m) :
    CircleSubmeanOn (fun z => (fsPotential m (v z) : EReal)) U := by
  simpa only [one_mul] using circleSubmeanOn_scaled_fsPotential hU hv i hi hm zero_le_one

namespace Reduction.Projective

variable {d : ℕ} {K : Set (Point d)}

/-- Nonemptiness of the class of normalized potentials with an arbitrary
nonnegative coefficient of the Fubini–Study potential. -/
theorem scaledNormalized_zero (hne : K.Nonempty) (hm : 0 < m) (hb : 0 ≤ b) :
    ScaledNormalized K m b (fun _ => 0) := by
  refine ⟨upperSemicontinuousOn_const, by rw [hne.image_const, sSup_singleton], ?_⟩
  intro U hU g _ v hv _ i hi
  simpa only [zero_add] using circleSubmeanOn_scaled_fsPotential hU hv i hi hm hb

/-- In Li §1, the normalized PSH test class contains the zero function
on every nonempty projective fibre for the indicated logarithmic scale. -/
theorem normalized_zero (hne : K.Nonempty) (hm : 0 < m) {t : ℂ} (ht : 0 < logLength t) :
    Normalized K m t (fun _ => 0) :=
  normalized_iff_scaled.mpr (scaledNormalized_zero hne hm (inv_pos.mpr ht).le)

end Reduction.Projective
end UniformSkoda
