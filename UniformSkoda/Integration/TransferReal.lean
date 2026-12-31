module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# The signed integral step in Li's Proposition 2.4

For a nonpositive potential `U`, the positive part of `U A` can occur
only on the source region. The lower bound for its signed integral
then bounds the negative part globally. A positive lower bound for
`A` on the target patch forces `U` to have a quantitative lower bound
on a subset of positive measure.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace UniformSkoda.Integration

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S T : Set X} {U A : X → ℝ} {B C D H b m ε : ℝ}

/-- Localize the positive part to the source. No measurability of
`S` is needed for the integral identity used here. -/
theorem transfer_pos_part (hB : 0 ≤ B) (hu : ∀ᵐ x ∂μ, U x ≤ 0)
    (ha : ∀ᵐ x ∂μ, -B ≤ A x) (hs : ∀ᵐ x ∂μ, x ∉ S → 0 ≤ A x)
    (hi : Integrable (fun x => U x * A x) μ)
    (hl : IntegrableOn U S μ) (hc : -C ≤ ∫ x in S, U x ∂μ) :
    (∫ x, max (U x * A x) 0 ∂μ) ≤ B * C := by
  have hz : ∀ᵐ x ∂μ, x ∉ S → max (U x * A x) 0 = 0 := by
    filter_upwards [hu, hs] with x hux hsx
    exact fun hx => max_eq_right (mul_nonpos_of_nonpos_of_nonneg hux (hsx hx))
  have huS : Integrable U (μ.restrict S) := hl
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz]
  calc
    _ ≤ ∫ x in S, (-B) * U x ∂μ := by
      apply integral_mono_ae hi.pos_part.integrableOn (huS.const_mul (-B))
      filter_upwards [ae_restrict_of_ae hu, ae_restrict_of_ae ha] with x hux hax
      exact max_le ((mul_le_mul_of_nonpos_left hax hux).trans_eq (mul_comm _ _))
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hB) hux)
    _ = (-B) * ∫ x in S, U x ∂μ := integral_const_mul _ _
    _ ≤ B * C := by linarith [mul_le_mul_of_nonneg_left hc hB]

/-- Control both the negative part and the total variation of `U A`.
The constants do not depend on the ambient mass or the target region. -/
theorem transfer_integrals (hB : 0 ≤ B) (hu : ∀ᵐ x ∂μ, U x ≤ 0)
    (ha : ∀ᵐ x ∂μ, -B ≤ A x) (hs : ∀ᵐ x ∂μ, x ∉ S → 0 ≤ A x)
    (hi : Integrable (fun x => U x * A x) μ) (hd : -D ≤ ∫ x, U x * A x ∂μ)
    (hl : IntegrableOn U S μ) (hc : -C ≤ ∫ x in S, U x ∂μ) :
    (∫ x, max (-(U x * A x)) 0 ∂μ) ≤ D + B * C ∧
    (∫ x, |U x * A x| ∂μ) ≤ D + 2 * B * C := by
  have hp := transfer_pos_part hB hu ha hs hi hl hc
  have he : (∫ x, U x * A x ∂μ) =
      (∫ x, max (U x * A x) 0 ∂μ) - (∫ x, max (-(U x * A x)) 0 ∂μ) := by
    rw [← integral_sub hi.pos_part hi.neg_part]
    exact integral_congr_ae (Eventually.of_forall fun _ => (posPart_sub_negPart _).symm)
  have hn : (∫ x, max (-(U x * A x)) 0 ∂μ) ≤ D + B * C := by linarith
  refine ⟨hn, ?_⟩
  have he' : (∫ x, |U x * A x| ∂μ) =
      (∫ x, max (U x * A x) 0 ∂μ) + (∫ x, max (-(U x * A x)) 0 ∂μ) := by
    rw [← integral_add hi.pos_part hi.neg_part]
    exact integral_congr_ae (Eventually.of_forall fun _ => (posPart_add_negPart _).symm)
  linarith

/-- Every strictly positive slack yields a positive-measure subset
of the target. This also works when the target has infinite mass. -/
theorem transfer_measure_pos (hb : 0 < b) (hm : 0 < m) (hε : 0 < ε)
    (hT : MeasurableSet T) (hμ : ENNReal.ofReal m ≤ μ T) (ht : ∀ x ∈ T, b ≤ A x)
    (hi : Integrable (fun x => U x * A x) μ)
    (hn : (∫ x, max (-(U x * A x)) 0 ∂μ) ≤ H) :
    0 < μ {x | x ∈ T ∧ -(H + ε) / (m * b) ≤ U x} := by
  let N := fun x => max (-(U x * A x)) 0
  have hN : 0 ≤ N := fun _ => le_max_right _ _
  have hH : 0 ≤ H := (integral_nonneg hN).trans hn
  have hK : 0 < (H + ε) / m := by positivity
  by_contra! hzero
  have hbad : ∀ᵐ x ∂μ, ¬(x ∈ T ∧ -(H + ε) / (m * b) ≤ U x) := by
    rw [ae_iff]
    simpa only [not_not] using (nonpos_iff_eq_zero.mp hzero)
  have hpoint : ∀ᵐ x ∂μ.restrict T, (H + ε) / m ≤ N x := by
    filter_upwards [ae_restrict_mem hT, ae_restrict_of_ae hbad] with x hx hbadx
    have hx' : U x < -(H + ε) / (m * b) := lt_of_not_ge fun he => hbadx ⟨hx, he⟩
    rw [neg_div] at hx'
    have hl : (H + ε) / (m * b) ≤ -U x := by linarith
    have hp : 0 ≤ -U x := le_trans (by positivity) hl
    calc
      _ = (H + ε) / (m * b) * b := by field_simp
      _ ≤ -U x * b := mul_le_mul_of_nonneg_right hl hb.le
      _ ≤ -U x * A x := mul_le_mul_of_nonneg_left (ht x hx) hp
      _ = -(U x * A x) := neg_mul _ _
      _ ≤ N x := le_max_left _ _
  have hle : ENNReal.ofReal (H + ε) ≤ ENNReal.ofReal H := by
    calc
      _ = ENNReal.ofReal ((H + ε) / m) * ENNReal.ofReal m := by
        rw [← ENNReal.ofReal_mul hK.le, div_mul_cancel₀ _ hm.ne']
      _ ≤ ENNReal.ofReal ((H + ε) / m) * μ T := mul_le_mul_right hμ _
      _ = ∫⁻ _ in T, ENNReal.ofReal ((H + ε) / m) ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in T, ENNReal.ofReal (N x) ∂μ :=
        lintegral_mono_ae (hpoint.mono fun _ h => ENNReal.ofReal_le_ofReal h)
      _ ≤ ∫⁻ x, ENNReal.ofReal (N x) ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (∫ x, N x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hi.neg_part (Eventually.of_forall hN)).symm
      _ ≤ ENNReal.ofReal H := ENNReal.ofReal_le_ofReal hn
  exact (not_le_of_gt (lt_add_of_pos_right H hε)) ((ENNReal.ofReal_le_ofReal_iff hH).mp hle)

/-- Li §2.3, the last real integral estimate and a point in the target. -/
theorem transfer (hB : 0 ≤ B) (hb : 0 < b) (hm : 0 < m)
    (hu : ∀ᵐ x ∂μ, U x ≤ 0) (ha : ∀ᵐ x ∂μ, -B ≤ A x)
    (hs : ∀ᵐ x ∂μ, x ∉ S → 0 ≤ A x)
    (hT : MeasurableSet T) (hμ : ENNReal.ofReal m ≤ μ T) (ht : ∀ x ∈ T, b ≤ A x)
    (hi : Integrable (fun x => U x * A x) μ) (hd : -D ≤ ∫ x, U x * A x ∂μ)
    (hl : IntegrableOn U S μ) (hc : -C ≤ ∫ x in S, U x ∂μ) :
    (∫ x, |U x * A x| ∂μ) ≤ D + 2 * B * C ∧
      ∃ x ∈ T, -(D + B * C + 1) / (m * b) ≤ U x := by
  obtain ⟨hn, habs⟩ := transfer_integrals hB hu ha hs hi hd hl hc
  have hp := transfer_measure_pos hb hm zero_lt_one hT hμ ht hi hn
  obtain ⟨x, hx, hux⟩ := nonempty_of_measure_ne_zero hp.ne'
  exact ⟨habs, x, hx, hux⟩

end UniformSkoda.Integration
