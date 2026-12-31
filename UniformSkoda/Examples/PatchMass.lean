module

public import UniformSkoda.Examples.PatchMassVolume
public import UniformSkoda.Snc.Cover
public import UniformSkoda.WeightedNormalize

/-!
# A concrete logarithmic probability on a maximal SNC chart

Li §2.6, (4) and Theorem 2.9. Take all component orders zero and
push forward the logarithmic measure of one compact coordinate region
of radius one half. When this chart meets the maximal number of
components the prescribed logarithmic factor leaves mass bounded
above and away from zero. Both this exact chart measure and its
probability normalization satisfy uniform Skoda estimates.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family.Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [MeasurableSpace X]
    [Fintype I] {d : ℕ} {S : Family E X I d} (P : S.Polydisc)

/-- The actual Cartesian measure on one chart in (4), with all weights zero.
The bound on the norm includes the dependent coordinate. -/
@[expose] def patchMeasure (t : ℂ) : Measure X :=
  ENNReal.ofReal (1 / logLength t ^ S.exponent (fun _ => 0)) •
    ((logMeasure P.p P.q).restrict (cartesianMargin P.p P.q (t / P.a) (1/2))).map (P.param t)

/-- Divide by the true mass of this chart on the given fibre. -/
@[expose] def patchProbability (t : ℂ) : Measure X := normalizedMeasure (P.patchMeasure t)

variable [BorelSpace X]

omit [MeasurableSpace X] [Fintype I] [BorelSpace X] in
private theorem margin_subset_domain (t : ℂ) :
    cartesianMargin P.p P.q (t / P.a) (1/2) ⊆ independentDomain P.p P.q (t / P.a) := by
  intro z hz
  exact ⟨hz.1, mem_ball_zero_iff.mpr (hz.2.trans_lt (by norm_num))⟩

omit [Fintype I] in
theorem aemeasurable_patchParam (t : ℂ) :
    AEMeasurable (P.param t)
      ((logMeasure P.p P.q).restrict (cartesianMargin P.p P.q (t / P.a) (1/2))) :=
  ((P.analytic_param t).continuousOn.mono (P.margin_subset_domain t)).aemeasurable
    (measurableSet_cartesianMargin _ _ _ _)

/-- The complement of the fibre has zero measure. -/
theorem patchMeasure_compl (t : ℂ) : P.patchMeasure t (S.fibre t)ᶜ = 0 := by
  have hm : MeasurableSet (S.fibre t) := S.continuous.measurable (measurableSet_singleton _)
  rw [patchMeasure, smul_apply, Measure.map_apply_of_aemeasurable
    (P.aemeasurable_patchParam t) hm.compl, Measure.restrict_apply'
    (measurableSet_cartesianMargin _ _ _ _)]
  have he : P.param t ⁻¹' (S.fibre t)ᶜ ∩ cartesianMargin P.p P.q (t / P.a) (1/2) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hz => hz.1 (P.param_mem t (P.margin_subset_domain t hz.2))
  rw [he, measure_empty, smul_zero]

theorem patchMeasure_univ (t : ℂ) :
    P.patchMeasure t univ = ENNReal.ofReal (1 / logLength t ^ S.exponent (fun _ => 0)) *
      logMeasure P.p P.q (cartesianMargin P.p P.q (t / P.a) (1/2)) := by
  rw [patchMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply_of_aemeasurable (P.aemeasurable_patchParam t) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]

/-- Exact chart formula, valid for every measurable nonnegative integrand. -/
theorem lintegral_patchMeasure (t : ℂ) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in S.fibre t, f x ∂P.patchMeasure t) =
      ENNReal.ofReal (1 / logLength t ^ S.exponent (fun _ => 0)) *
        ∫⁻ z in cartesianMargin P.p P.q (t / P.a) (1/2), polarDensity z * f (P.param t z) := by
  have hm := measurableSet_cartesianMargin P.p P.q (t / P.a) (1/2)
  have hfin : ∀ᵐ z ∂volume.restrict (cartesianMargin P.p P.q (t / P.a) (1/2)),
      polarDensity z < ⊤ := by
    filter_upwards [ae_restrict_mem hm] with z hz
    exact ENNReal.prod_lt_top fun j _ => ENNReal.inv_lt_top.mpr
      (pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr
        (norm_pos_iff.mpr (hz.1 j)))))
  have hs : ∀ᵐ x ∂P.patchMeasure t, x ∈ S.fibre t := ae_iff.mpr (P.patchMeasure_compl t)
  rw [Measure.restrict_eq_self_of_ae_mem hs, patchMeasure, lintegral_smul_measure, smul_eq_mul,
    lintegral_map' hf.aemeasurable (P.aemeasurable_patchParam t), logMeasure,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume measurable_polarDensity
      _ hm hfin]
  rfl

/-- A chart of maximal depth has uniformly positive finite mass, before
division by the exact total mass. -/
theorem patchMass_bounds (hp : P.p = S.exponent (fun _ => 0)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal c ≤ P.patchMeasure t univ ∧ P.patchMeasure t univ ≤ ENNReal.ofReal C := by
  obtain ⟨c, C, hc, hC, h⟩ := logMeasure_cartesianMargin_bounds P.p P.q P.a_ne
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [h, tendsto_logLength.eventually (eventually_gt_atTop 0)] with t ht hL
  have he (b : ℝ) : ENNReal.ofReal (1 / logLength t ^ P.p) *
      ENNReal.ofReal (b * logLength t ^ P.p) = ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [P.patchMeasure_univ, ← hp]
  exact ⟨(he c).symm.trans_le (mul_le_mul_right ht.1 _),
    (mul_le_mul_right ht.2 _).trans_eq (he C)⟩

variable [T2Space X]

/-- The chart alone supplies (4) for the family of measures supported
on that chart. This estimate does not require maximal depth. -/
theorem patchMeasure_estimate
    (hV : ∃ V ∈ S.frames, MapsTo P.map (closedBall 0 1) V.domain) :
    ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ u, S.Normalized t u →
        (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂P.patchMeasure t) ≤
          ENNReal.ofReal A := by
  refine theorem_2_9_cover S (fun _ => 0) (fun _ => le_rfl) ⟨P.label none, rfl⟩
    P.patchMeasure ({()} : Finset Unit) (fun _ => P) (fun _ _ => hV)
    (fun _ _ => univ) (.of_forall fun _ _ _ =>
      mem_iUnion₂.mpr ⟨(), Finset.mem_singleton_self _, mem_univ _⟩) ?_
  intro _ _
  refine ⟨1/2, 1, by norm_num, by norm_num, zero_lt_one, .of_forall fun t f hf => ?_⟩
  simp only [inter_univ, P.lintegral_patchMeasure t f hf, cartesianMargin, mem_univ, and_true,
    independentWeight, Function.comp_apply, mul_zero, Real.rpow_zero, Finset.prod_const_one,
    ENNReal.ofReal_one, one_mul, param]
  exact le_rfl

/-- The probability on a maximal chart is supported on the original
fibre and satisfies the uniform exponential estimate for every
normalized potential in Li's class. -/
theorem patchProbability_estimate (hp : P.p = S.exponent (fun _ => 0))
    (hV : ∃ V ∈ S.frames, MapsTo P.map (closedBall 0 1) V.domain) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      IsProbabilityMeasure (P.patchProbability t) ∧ P.patchProbability t (S.fibre t)ᶜ = 0 ∧
      ∀ u, S.Normalized t u →
        (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂P.patchProbability t) ≤
          ENNReal.ofReal C := by
  obtain ⟨c, B, hc, _, hmass⟩ := P.patchMass_bounds hp
  obtain ⟨δ, α, A, hδ, hα, hA, h⟩ := P.patchMeasure_estimate hV
  obtain ⟨ε, hε, hμ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmass)
  refine ⟨min δ ε, α, A / c, lt_min hδ hε, hα, div_pos hA hc, ?_⟩
  intro t ht ht'
  obtain ⟨htδ, htε⟩ := lt_min_iff.mp ht'
  obtain ⟨hl, hu⟩ := hμ (y := t) (by rwa [dist_zero_right]) (norm_pos_iff.mp ht)
  refine ⟨normalizedMeasure_probability ((ENNReal.ofReal_pos.mpr hc).trans_le hl)
    (hu.trans_lt ENNReal.ofReal_lt_top), normalizedMeasure_null (P.patchMeasure_compl t), ?_⟩
  intro u hnu
  rw [patchProbability, normalizedMeasure, setLIntegral_smul_measure, smul_eq_mul,
    ENNReal.ofReal_div_of_pos hc, ENNReal.div_eq_inv_mul]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr hl) (h t ht htδ u hnu)

end UniformSkoda.Snc.Family.Polydisc
