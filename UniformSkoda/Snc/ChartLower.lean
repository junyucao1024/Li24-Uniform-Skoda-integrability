module

public import UniformSkoda.Snc.LocalClass

/-!
# Chart measures as lower bounds for the majorant in Li (4)

A weighted measure from a fixed small chart satisfies the tests of any
finite collection of charts after multiplication by a scalar. The loss
depends only on the charts and weights. In particular this direction of
comparison does not require the pieces to cover the fibre.
-/

public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace UniformSkoda.Snc.Family.Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [MeasurableSpace X] [BorelSpace X]
    {d : ℕ} {S : Family E X I d} (P : S.Polydisc)

/-- All points used in the defining integral belong to the indicated fibre. -/
theorem chartMeasure_compl_fibre (a : I → ℝ) (t : ℂ) :
    P.chartMeasure a t (S.fibre t)ᶜ = 0 := by
  have hm : MeasurableSet (S.fibre t) := S.continuous.measurable (measurableSet_singleton _)
  have he : P.graphOver t (S.fibre t)ᶜ = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hz => hz.2 (P.graphParam_mem hz.1)
  rw [P.chartMeasure_apply a t hm.compl, he, setLIntegral_empty]

variable [Fintype I]

private theorem classAt_of_chart_bounds {ρ : Finset I → ℝ} {s : Finset S.Polydisc}
    {a : I → ℝ} {t : ℂ} {C : ℝ} {ν : Measure (S.fibre t)}
    (h : ∀ R ∈ s, (ν.map Subtype.val).restrict R.small ≤
      ENNReal.ofReal (C / logLength t ^ S.exponent a) • R.chartMeasure a t) :
    S.ClassAt ρ s a t C ν := by
  intro R hR
  have he := S.measurableEmbedding_fibre t
  have hle := R.restrict_piece (h R hR) ρ
  rw [he.restrict_map, ← R.comparison_map, ← Measure.map_smul _ he.measurable.aemeasurable] at hle
  refine Measure.le_iff.mpr fun A _ => ?_
  have hA := hle (Subtype.val '' A)
  rwa [he.map_apply, he.map_apply, he.injective.preimage_image] at hA

/-- A fixed chart contributes its entire weighted logarithmic volume on the
small polydisc, up to the normalization in (4) and one constant independent
of the tubular radii and parameter. This holds for arbitrary real orders. -/
theorem chartMeasure_le_majorant (a : I → ℝ) (s : Finset S.Polydisc) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ρ : Finset I → ℝ) (t : ℂ), t ≠ 0 → 0 < logLength t →
      (P.chartMeasure a t).restrict P.small ≤
        ENNReal.ofReal (K * logLength t ^ S.exponent a) •
          (S.classMajorant ρ s a t).map Subtype.val := by
  choose B _ hB using fun R : S.Polydisc => R.chartMeasure_le P a
  obtain ⟨D, hD⟩ := (s.finite_toSet.image B).bddAbove
  let K := max 1 D
  have hk : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K, hk, ?_⟩
  intro ρ t ht hL
  have hpow := pow_pos hL (S.exponent a)
  have hj := S.measurableEmbedding_fibre t
  let ν := ((P.chartMeasure a t).restrict P.small).comap (Subtype.val : S.fibre t → X)
  have hν : ν.map Subtype.val = (P.chartMeasure a t).restrict P.small := by
    unfold ν
    rw [hj.map_comap, Subtype.range_val]
    refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
    rw [Measure.restrict_apply' P.isOpen_small.measurableSet]
    exact measure_mono_null inter_subset_left (P.chartMeasure_compl_fibre a t)
  have hc : S.ClassAt ρ s a t (K * logLength t ^ S.exponent a) ν := by
    apply classAt_of_chart_bounds
    intro R hR
    rw [hν, mul_div_cancel_right₀ _ hpow.ne']
    have hb : B R ≤ K :=
      (hD (show B R ∈ B '' (s : Set S.Polydisc) from ⟨R, hR, rfl⟩)).trans (le_max_right _ _)
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply (hA.inter R.isOpen_small.measurableSet),
      smul_apply, smul_eq_mul]
    exact (hB R t ht _ ((hA.inter R.isOpen_small.measurableSet).inter P.isOpen_small.measurableSet)
      (fun _ hx => hx.1.2) inter_subset_right).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hb)
        (measure_mono (inter_subset_left.trans inter_subset_left)))
  have hh := Measure.map_mono (hc.le_smul_majorant (mul_pos hk hpow)) hj.measurable
  rwa [hν, Measure.map_smul _ hj.measurable.aemeasurable] at hh

end UniformSkoda.Snc.Family.Polydisc
