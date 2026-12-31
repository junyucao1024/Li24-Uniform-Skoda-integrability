module

public import UniformSkoda.Descent.Weights

/-!
# Equation (4) on a single compact coordinate piece

Apply the local Cartesian estimate to the indicator of a Borel set.
Extending the domain of the comparison integral is harmless. The
normalization by a larger power of the logarithm improves the estimate.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Descent

open MeasureTheory Metric
open scoped Topology ENNReal

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] {n m : ℕ}
    {S : Snc.Family E X I (n + 1)} [MeasurableSpace X] [BorelSpace X]
    {L : Model X} {μ : ℂ → Measure X}
    {b : (c : Chart X) → Option (Fin c.p) → ℝ}

omit [Fintype I] in
theorem chart_integral (P : S.Polydisc) (a : I → ℝ) (t : ℂ)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂P.chartMeasure a t) =
      ∫⁻ z in independentDomain P.p P.q (t/P.a), P.classDensity a t z * f (P.param t z) := by
  have hp := (P.analytic_param t).continuousOn.aemeasurable (μ := volume)
    (isOpen_independentDomain P.p P.q (t / P.a)).measurableSet
  rw [Snc.Family.Polydisc.chartMeasure, lintegral_map' hf.aemeasurable
    (hp.mono_ac (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀ (P.measurable_classDensity a t).aemeasurable
    (hf.comp_aemeasurable hp)

/-- The fibre measure assigning mass only to this coordinate piece. -/
@[expose] def pieceMeasure (P : S.Polydisc) (μ : ℂ → Measure X) (t : ℂ) :
    Measure (S.fibre t) :=
  ((μ t).restrict P.core).comap Subtype.val

omit [Fintype I] in
theorem piece_map (P : S.Polydisc) (μ : ℂ → Measure X) (t : ℂ) :
    (pieceMeasure P μ t).map Subtype.val = (μ t).restrict (S.fibre t ∩ P.core) := by
  rw [pieceMeasure,(S.measurableEmbedding_fibre t).map_comap,Subtype.range_val,
    Measure.restrict_restrict (show MeasurableSet (S.fibre t) from
      (S.model.isClosed_fibre t).measurableSet)]

theorem comparison (P : S.Polydisc) (V : Snc.Frame X) (hv : MapsTo P.map (closedBall 0 1) V.domain)
    (hπ : L.π = S.π) (hc : P.toChart V hv ∈ L.atlas) (hμ : L.ClassUpper μ m b)
    {a : I → ℝ} (ha : ∀ j, a (P.label j) ≤ b (P.toChart V hv) j) (hm : S.exponent a ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      (pieceMeasure P μ t).map Subtype.val ≤
        ENNReal.ofReal (C / logLength t ^ S.exponent a) • P.chartMeasure a t := by
  let c := P.toChart V hv
  obtain ⟨C,hC,h⟩ := hμ _ hc
  refine ⟨C,hC,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,tendsto_logLength.eventually
    (eventually_ge_atTop 1)] with t ht hn hL
  rw [piece_map]
  refine Measure.le_iff.mpr fun U hU => ?_
  let f := U.indicator (1 : X → ℝ≥0∞)
  have hf : Measurable f := measurable_one.indicator hU
  have hi := ht f hf
  rw [c.lintegral_lift_innerBox hn] at hi
  have he : S.fibre t ∩ P.core = L.fibre t ∩ c.core := by
    rw [Snc.Family.fibre,Model.fibre,hπ]
    rfl
  rw [he,← lintegral_indicator_one hU,← lintegral_indicator_one hU,
    lintegral_smul_measure,smul_eq_mul,chart_integral P a t f hf]
  apply hi.trans
  apply mul_le_mul'
  · apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_left hC.le (pow_pos (zero_lt_one.trans_le hL) _)
      (pow_le_pow_right₀ hL hm)
  have hs := independentBox_subset_independentDomain P.p P.q
    (div_ne_zero (show t ≠ 0 from hn) P.a_ne)
  apply le_trans _ (lintegral_mono_set hs)
  apply setLIntegral_mono' (measurableSet_independentBox _ _ _)
  intro z hz
  exact mul_le_mul_left (weight_le P ha hn (hs hz)) _

/-- Each restricted measure passes the test in *any* adapted chart.
The change-of-variable theorem for equation (4) is applied only on the
overlap with the given compact piece. -/
theorem local_class (P : S.Polydisc) (V : Snc.Frame X) (hv : MapsTo P.map (closedBall 0 1) V.domain)
    (hπ : L.π = S.π) (hc : P.toChart V hv ∈ L.atlas) (hμ : L.ClassUpper μ m b)
    {a : I → ℝ} (ha : ∀ j, a (P.label j) ≤ b (P.toChart V hv) j) (hm : S.exponent a ≤ m) :
    S.LocalClassBound a (pieceMeasure P μ) := by
  obtain ⟨C,hC,h⟩ := comparison P V hv hπ hc hμ ha hm
  intro R
  obtain ⟨B,hB,he⟩ := R.chartMeasure_le P a
  refine ⟨B*C,mul_pos hB hC,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with t hl ht
  have hm : MeasurableSet P.small := P.isOpen_small.measurableSet
  refine Measure.le_iff.mpr fun U hU => ?_
  have hu := hU.inter R.isOpen_small.measurableSet
  have hc := hu.inter hm
  have hv := Measure.le_iff.mp hl _ hc
  have h₀ : (pieceMeasure P μ t).map Subtype.val (U ∩ R.small) =
      (pieceMeasure P μ t).map Subtype.val (U ∩ R.small ∩ P.small) := by
    rw [piece_map,Measure.restrict_apply hu,Measure.restrict_apply hc,inter_assoc (U ∩ R.small) P.small,
      inter_eq_self_of_subset_right (show S.fibre t ∩ P.core ⊆ P.small from
        inter_subset_right.trans (core_small P))]
  rw [Measure.restrict_apply hU,h₀]
  apply hv.trans
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,mul_div_assoc,
    ENNReal.ofReal_mul hB.le,mul_comm (ENNReal.ofReal B),mul_assoc]
  apply mul_le_mul_right
  exact (he t ht _ hc (fun _ hx => hx.1.2) inter_subset_right).trans
    (mul_le_mul_right (measure_mono (inter_subset_left.trans inter_subset_left)) _)

end UniformSkoda.Descent
