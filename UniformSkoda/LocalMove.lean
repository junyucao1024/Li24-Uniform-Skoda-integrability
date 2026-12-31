module

public import PshLines.FirstPass.PshDiscLocalGlobal
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Moving a near-maximum inside one ball

In the Harnack argument of Li §2.3 one needs the loss to depend linearly on
the initial deficit and to vanish when the deficit is zero. The strict
monotonicity of the nonnegative integral handles both cases.
-/

public section

open Set Metric MeasureTheory PshLines
open scoped ENNReal

namespace UniformSkoda

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An upper bound and a lower bound at the center produce one point in any
included open ball with deficit at most the original deficit times a constant
depending only on the two radii and the Haar measure. -/
theorem psh_move (μ : Measure E) [μ.IsAddHaarMeasure] {a b : E} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hsr : ball b s ⊆ ball a r)
    {v : E → EReal} (hv : PlurisubharmonicOn v (ball a r)) {M L : ℝ}
    (hm : ∀ x ∈ ball a r, v x ≤ (M : EReal)) (hl : (L : EReal) ≤ v a) :
    ∃ x ∈ ball b s,
      ((M - (μ.real (ball 0 r) / μ.real (ball 0 s) + 1) * (M - L) : ℝ) : EReal) ≤ v x := by
  have hml := EReal.coe_le_coe_iff.mp (hl.trans (hm _ (mem_ball_self hr)))
  have hD := sub_nonneg.mpr hml
  let C := (μ.real (ball 0 r) / μ.real (ball 0 s) + 1) * (M - L)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdef : ((M : EReal) - v a).toENNReal ≤ ENNReal.ofReal (M - L) := by
    have hh := EReal.sub_le_sub (le_refl (M : EReal)) hl
    rw [← EReal.coe_sub] at hh
    exact (EReal.toENNReal_le_toENNReal hh).trans_eq (EReal.real_coe_toENNReal _)
  have hub : (∫⁻ x in ball b s, ((M : EReal) - v x).toENNReal ∂μ) ≤
      μ (ball (0 : E) r) * ENNReal.ofReal (M - L) :=
    (lintegral_mono_set hsr).trans
      ((hv.discPshOn.ball_deficit_le μ a r M Subset.rfl hm).trans (mul_le_mul_right hdef _))
  have hconst : (∫⁻ _x in ball b s, ENNReal.ofReal C ∂μ) =
      ENNReal.ofReal C * μ (ball (0 : E) s) := by
    rw [lintegral_const, Measure.restrict_apply_univ, Measure.addHaar_ball_center]
  have hlo : μ (ball (0 : E) r) * ENNReal.ofReal (M - L) ≤
      (∫⁻ _x in ball b s, ENNReal.ofReal C ∂μ) := by
    have hsp : 0 < μ.real (ball (0 : E) s) :=
      ENNReal.toReal_pos (measure_ball_pos μ _ hs).ne' measure_ball_lt_top.ne
    rw [hconst, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD, ENNReal.toReal_ofReal hC]
    change μ.real (ball (0 : E) r) * (M - L) ≤ C * μ.real (ball (0 : E) s)
    dsimp [C]
    rw [mul_right_comm, add_mul, div_mul_cancel₀ _ hsp.ne', one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsp.le) hD
  by_contra! hh
  refine (not_lt_of_ge (hub.trans hlo)) ?_
  refine lintegral_strict_mono (by simp [(measure_ball_pos μ b hs).ne'])
    (hv.discPshOn.aemeasurable_deficit_restrict measurableSet_ball hsr M μ)
    (by rw [hconst]; finiteness) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [← EReal.real_coe_toENNReal]
  apply EReal.toENNReal_lt_toENNReal (EReal.coe_nonneg.mpr hC)
  have hlt := EReal.sub_lt_sub_of_le_of_gt (le_refl (M : EReal)) (hh x hx)
    (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
  rw [← EReal.coe_sub, sub_sub_cancel] at hlt
  exact hlt

end UniformSkoda
