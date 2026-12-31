module

public import UniformSkoda.Snc.ChartMeasure

/-!
# Positivity of the local comparison measure in Li (4)

All divisorial coordinates, including the dependent one, are nonzero
on a nonzero fibre. The weighted density is therefore strictly positive
for arbitrary real weights. Every open subset of the small polydisc
meeting the fibre has a nonempty open preimage in the graph domain.
-/

public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace UniformSkoda.Snc.Family.Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d} (P : S.Polydisc)

theorem classDensity_pos (a : I → ℝ) {t : ℂ} (ht : t ≠ 0)
    {z : LogSpace P.p P.q} (hz : ∀ j, z.1 j ≠ 0) : 0 < P.classDensity a t z := by
  have hw : 0 < independentWeight (t / P.a) (a ∘ P.label) z :=
    ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
      (norm_pos_iff.mpr (cartesianFibre_ne_zero (div_ne_zero ht P.a_ne) hz i)) _)
  have hp : polarDensity z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ =>
      ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  exact pos_iff_ne_zero.mpr (mul_ne_zero hw.ne' hp)

theorem isOpen_graphOver (t : ℂ) {U : Set X} (ho : IsOpen U) : IsOpen (P.graphOver t U) :=
  (P.continuousOn_graphParam t).isOpen_inter_preimage (P.isOpen_graphDomain t) ho

variable [MeasurableSpace X] [BorelSpace X]

/-- The chart measure charges every nonempty relatively open part of
the punctured fibre inside the small polydisc. -/
theorem chartMeasure_pos (a : I → ℝ) {t : ℂ} (ht : t ≠ 0) {U : Set X} (ho : IsOpen U)
    (hne : (S.fibre t ∩ (P.small ∩ U)).Nonempty) :
    0 < P.chartMeasure a t (P.small ∩ U) := by
  have hu := P.isOpen_small.inter ho
  rw [← P.image_graphOver ht inter_subset_left, image_nonempty] at hne
  rw [P.chartMeasure_apply a t hu.measurableSet]
  apply (setLIntegral_pos_iff ((P.measurable_classDensity a t).comp
    (flatten P.graphDim).symm.continuous.measurable)).mpr
  refine ((P.isOpen_graphOver t hu).measure_pos volume hne).trans_le (measure_mono ?_)
  exact fun z hz => ⟨(P.classDensity_pos a ht (z := (flatten P.graphDim).symm z) hz.1.1).ne', hz⟩

end UniformSkoda.Snc.Family.Polydisc
