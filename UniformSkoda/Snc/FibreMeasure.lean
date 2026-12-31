module

public import UniformSkoda.Snc.ClassMeasureLog
public import UniformSkoda.Snc.Fibre

/-!
# The comparison measure of (4) on an actual fibre

Restrict the logarithmic coordinate domain to the chosen piece of
each quantitative stratum. After applying the graph map the result
is supported on the fibre, so it defines a measure there. Domination
of measures on this subspace is equivalent to the original chart test.
-/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family.Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    {d : ℕ} {S : Family E X I d} (P : S.Polydisc) (ρ : Finset I → ℝ) (a : I → ℝ)

/-- The weighted logarithmic measure on the chart piece in the fibre,
before multiplication by the normalizing factor in (4). -/
@[expose] def comparison (t : ℂ) : Measure (S.fibre t) :=
  (P.classMeasure ρ a t).comap Subtype.val

theorem comparison_map (t : ℂ) :
    (P.comparison ρ a t).map Subtype.val = P.classMeasure ρ a t := by
  rw [comparison, (S.measurableEmbedding_fibre t).map_comap, Subtype.range_val]
  refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
  exact measure_mono_null (compl_subset_compl.mpr inter_subset_left)
    (P.classMeasure_compl ρ a t)

/-- The map is the adapted parametrization and the weight is the full
product, including the eliminated coordinate. -/
theorem comparison_map_log (t : ℂ) :
    (P.comparison ρ a t).map Subtype.val =
      (((logMeasure P.p P.q).restrict (P.classDomain ρ t)).withDensity
        (independentWeight (t / P.a) (a ∘ P.label))).map (P.param t) :=
  (P.comparison_map ρ a t).trans (P.classMeasure_eq_logMeasure ρ a t)

omit [Fintype I] in
private theorem map_le_iff {t : ℂ} (μ ν : Measure (S.fibre t)) :
    μ.map Subtype.val ≤ ν.map Subtype.val ↔ μ ≤ ν := by
  have hj := S.measurableEmbedding_fibre t
  refine ⟨fun h => Measure.le_iff.mpr fun s _ => ?_, fun h => Measure.map_mono h hj.measurable⟩
  have hs := h (Subtype.val '' s)
  rwa [hj.map_apply, hj.map_apply, hj.injective.preimage_image] at hs

theorem stratumBound_iff_fibre_measure (μ : ∀ t : ℂ, Measure (S.fibre t)) :
    P.StratumBound ρ a (fun t => (μ t).map Subtype.val) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        (μ t).restrict (Subtype.val ⁻¹' P.piece ρ) ≤
          ENNReal.ofReal (C / logLength t ^ S.exponent a) • P.comparison ρ a t := by
  rw [P.stratumBound_iff_measure]
  refine exists_congr fun C => and_congr_right fun _ => ?_
  apply eventually_congr
  exact Eventually.of_forall fun t => by
    have hj := S.measurableEmbedding_fibre t
    have hv : (Subtype.val : S.fibre t → X) ⁻¹' S.fibre t = univ :=
      eq_univ_of_forall fun z => z.property
    rw [hj.restrict_map, preimage_inter, hv, univ_inter, ← map_le_iff,
      Measure.map_smul _ hj.measurable.aemeasurable, P.comparison_map]

end UniformSkoda.Snc.Family.Polydisc
