module

public import UniformSkoda.Snc.ChartMeasure
public import UniformSkoda.Snc.ClassWeights
public import UniformSkoda.Snc.ClassJacobian

/-!
# Uniform comparison of the local measures in Li (4)

First compare the densities on overlapping charts by the full
monomial and the ambient Jacobian. The real change of variables on the
graphs then gives the comparison on every measurable part of the
overlap. The constant is chosen before the nonzero fibre and even
before the tubular neighbourhoods.
-/

public section
noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace UniformSkoda.Snc.Family.Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] {d : ℕ} {S : Family E X I d}
    (P R : S.Polydisc) (a : I → ℝ)

/-- Use the determinant in the direction from `P` to `R`. Multiplying
the target density by this determinant gives the pulled-back density. -/
theorem classDensity_graphTransition_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℂ, t ≠ 0 → ∀ (z w : Fin (d - 1) → ℂ),
      z ∈ P.graphDomain t → w ∈ R.graphDomain t →
      ‖P.graph t z‖ < 1 / (2 : ℝ) → ‖R.graph t w‖ < 1 / (2 : ℝ) →
      R.graphParam t w = P.graphParam t z →
      ENNReal.ofReal |(fderiv ℝ (P.graphTransition R t) z).det| *
          R.classDensity a t ((flatten R.graphDim).symm w) ≤
        ENNReal.ofReal C * P.classDensity a t ((flatten P.graphDim).symm z) := by
  obtain ⟨A, hA, ha⟩ := R.independentWeight_le P a
  obtain ⟨B, hB, hb⟩ := P.polarDensity_graphTransition_le R
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro t ht z w hz hw hp hr he
  have h₁ := ha t ht ((flatten R.graphDim).symm w) ((flatten P.graphDim).symm z)
    hw.1 hz.1 hr hp he
  have h₂ := hb t ht z w hz hw hp hr he
  rw [classDensity, classDensity, ENNReal.ofReal_mul hA.le]
  calc
    _ = _ := mul_comm _ _
    _ = _ := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul' h₁ h₂
    _ = _ := by ac_rfl

variable [MeasurableSpace X] [BorelSpace X]

/-- Local weighted logarithmic volumes are uniformly comparable on
arbitrary overlaps. Exchanging `P` and `R` gives the reverse inequality. -/
theorem chartMeasure_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℂ, t ≠ 0 → ∀ A : Set X, MeasurableSet A →
      A ⊆ P.small → A ⊆ R.small → R.chartMeasure a t A ≤ ENNReal.ofReal C * P.chartMeasure a t A := by
  obtain ⟨C, hc, h⟩ := P.classDensity_graphTransition_le R a
  refine ⟨C, hc, ?_⟩
  intro t ht A hA hp hr
  have hm := P.measurableSet_graphOver t hA
  have hj := P.graphTransition_bijOn R ht hp hr
  have hd (z) (hz : z ∈ P.graphOver t A) :
      HasFDerivWithinAt (P.graphTransition R t) (fderiv ℝ (P.graphTransition R t) z)
        (P.graphOver t A) z := by
    obtain ⟨hw, he⟩ := P.graphTransition_mem R ht hr hz
    exact ((P.analyticAt_graphTransition R hz.1 hw.1 he).differentiableAt.restrictScalars
      ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [P.chartMeasure_apply a t hA, R.chartMeasure_apply a t hA, ← hj.image_eq,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hd hj.injOn,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hm fun z hz => ?_
  obtain ⟨hw, he⟩ := P.graphTransition_mem R ht hr hz
  exact h t ht _ _ hz.1 hw.1 ((P.graph_norm_lt_iff hz.1).mpr (hp hz.2))
    ((R.graph_norm_lt_iff hw.1).mpr (hr hw.2)) he

/-- The comparison on the smaller chart can be used with arbitrary
source and target stratum pieces. -/
theorem classMeasure_restrict_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℂ, t ≠ 0 → ∀ ρ,
      (R.classMeasure ρ a t).restrict P.small ≤ ENNReal.ofReal C • P.chartMeasure a t := by
  obtain ⟨C, hc, h⟩ := P.chartMeasure_le R a
  refine ⟨C, hc, fun t ht ρ => Measure.le_iff.mpr fun A hA => ?_⟩
  rw [R.classMeasure_eq_restrict, Measure.restrict_apply hA, Measure.restrict_apply
    (hA.inter P.isOpen_small.measurableSet), smul_apply, smul_eq_mul]
  exact (h t ht _ ((hA.inter P.isOpen_small.measurableSet).inter (R.isOpen_piece ρ).measurableSet)
    (fun _ hx => hx.1.2) (fun _ hx => hx.2.1)).trans
      (mul_le_mul_of_nonneg_left (measure_mono (inter_subset_left.trans inter_subset_left)) zero_le)

end UniformSkoda.Snc.Family.Polydisc
