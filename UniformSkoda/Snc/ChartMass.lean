module

public import UniformSkoda.Snc.ChartMeasure
public import UniformSkoda.Snc.ClassMeasureMass
public import UniformSkoda.WeightedLower

/-!
# A positive lower bound for the logarithmic chart measure

Li, §2.6, equation (4). Choose a chart through a maximal intersection
of zero-weight components. The inner logarithmic box maps into the
open half-polydisc and already contributes the full logarithmic order
to its weighted measure. Positive weights on further components meeting
the same chart are allowed.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [MeasurableSpace X] [BorelSpace X]
    {d : ℕ} (S : Family E X I d) {a : I → ℝ}

namespace Polydisc

variable {S} (P : S.Polydisc)

/-- The full integral over the inner logarithmic box counts towards
the measure of the small chart, including the dependent coordinate. -/
theorem innerBox_le_chartMeasure (a : I → ℝ) {t : ℂ} (ht : t ≠ 0) :
    (∫⁻ z in innerBox P.p P.q (logLength (t / P.a)),
      logWeight (logLength (t / P.a)) (a ∘ P.label) z) ≤ P.chartMeasure a t P.small := by
  have hs := div_ne_zero ht P.a_ne
  have hd := (isOpen_independentDomain P.p P.q (t / P.a)).measurableSet
  have hf := (P.analytic_param t).continuousOn.aemeasurable (μ := volume) hd
  rw [chartMeasure, Measure.map_apply_of_aemeasurable
    (hf.mono_ac (withDensity_absolutelyContinuous _ _)) P.isOpen_small.measurableSet,
    withDensity_apply', Measure.restrict_restrict' hd]
  have he := lintegral_weighted_innerBox (q := P.q) hs (a ∘ P.label) (fun _ => 1)
  simp only [mul_one] at he
  apply he.trans_le
  apply lintegral_mono_set
  intro z hz
  refine ⟨?_, independentBox_subset_independentDomain P.p P.q hs hz⟩
  apply mem_image_of_mem
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff (by positivity)]
  refine ⟨fun i => ?_, hz.2.2.trans_lt (by norm_num)⟩
  have h := hz.1 i
  rw [← neg_log_norm_cartesianFibre hs hz.2.1] at h
  rw [← Real.log_lt_log_iff (norm_pos_iff.mpr (cartesianFibre_ne_zero hs hz.2.1 i))
    (by positivity), one_div, Real.log_inv]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    Nat.cast_nonneg (α := ℝ) P.p]

end Polydisc

variable [Fintype I]

/-- The exponent from the zero-weight intersections is achieved by
one fixed adapted chart for all sufficiently small nonzero fibres. -/
theorem exists_chartMeasure_lower (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) :
    ∃ (P : S.Polydisc) (c : ℝ), 0 < c ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal (c * logLength t ^ S.exponent a) ≤ P.chartMeasure a t P.small := by
  have : Nonempty I := hz.nonempty
  obtain ⟨_, ⟨P, V, hV, hm, rfl⟩, hcard⟩ := S.components.maximal_chart hz
  rw [S.exponent_eq] at hcard
  simp only [Model.Components.weights, P.label_eq hV hm] at hcard
  let m := S.exponent a
  obtain ⟨T₀, c, hc, h⟩ := weighted_innerBox_lower P.q m (a ∘ P.label) (fun _ => ha _) hcard
  let A := P.toChart V hm
  refine ⟨P, c / 2 ^ m, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, A.eventually_length T₀, A.eventually_length 0,
    tendsto_logLength.eventually (eventually_ge_atTop 0)] with t ht hT hA hL
  refine le_trans ?_ ((h (A.length t) hT.1).trans (P.innerBox_le_chartMeasure a ht))
  apply ENNReal.ofReal_le_ofReal
  have hpow := pow_le_pow_left₀ (div_nonneg hL zero_le_two)
    (show logLength t / 2 ≤ A.length t by simpa using hA.2.1) m
  apply le_trans _ (mul_le_mul_of_nonneg_left hpow hc.le)
  rw [div_pow]
  exact le_of_eq (by unfold m; ring)

end UniformSkoda.Snc.Family
