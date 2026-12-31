module

public import UniformSkoda.Snc.ClassMeasure
public import UniformSkoda.TestFunction.VolumeTransition

/-!
# The weighted logarithmic volume on a complete SNC chart

Li §2.6, (4). Work first without a choice of tubular neighbourhoods.
The chart measure on the open part of the product fibre restricts to
the comparison measure on any of its stratum pieces. Put the independent
coordinates of different charts in the same vector space, so that the
real change-of-variables theorem applies even when the numbers of local
branches differ.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family.Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d} (P R : S.Polydisc)

/-- Independent coordinates above a set in the total space, including
the condition that all coordinates stay in the open polydisc. -/
@[expose] def graphOver (t : ℂ) (A : Set X) : Set (Fin (d - 1) → ℂ) :=
  P.graphDomain t ∩ P.graphParam t ⁻¹' A

theorem image_graphOver {t : ℂ} (ht : t ≠ 0) {A : Set X} (hA : A ⊆ P.small) :
    P.graphParam t '' P.graphOver t A = S.fibre t ∩ A := by
  rw [graphOver, image_inter_preimage, P.graph_target ht, inter_assoc]
  exact congrArg (S.fibre t ∩ ·) (inter_eq_self_of_subset_right
    (hA.trans (image_mono (ball_subset_ball (by norm_num : (1 : ℝ)/2 ≤ 1)))))

theorem graph_norm_lt_iff {t : ℂ} {z : Fin (d - 1) → ℂ} (hz : z ∈ P.graphDomain t) :
    ‖P.graph t z‖ < 1 / (2 : ℝ) ↔ P.graphParam t z ∈ P.small := by
  constructor
  · exact fun h => mem_image_of_mem P.map (mem_ball_zero_iff.mpr h)
  · rintro ⟨w, hw, he⟩
    have hw' : w ∈ ball 0 1 :=
      ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1) hw
    have e := P.map.injOn (P.source (ball_subset_closedBall hw'))
      (P.source (ball_subset_closedBall (P.graph_mem hz))) he
    rw [← e]
    exact mem_ball_zero_iff.mp hw

theorem graphTransition_mem {t : ℂ} (ht : t ≠ 0) {A : Set X} (hA : A ⊆ R.small)
    {z : Fin (d - 1) → ℂ} (hz : z ∈ P.graphOver t A) :
    P.graphTransition R t z ∈ R.graphOver t A ∧
      R.graphParam t (P.graphTransition R t z) = P.graphParam t z := by
  have h : P.graphParam t z ∈ R.graphParam t '' R.graphOver t A :=
    (R.image_graphOver ht hA).symm ▸ (show P.graphParam t z ∈ S.fibre t ∩ A from
      ⟨P.graphParam_mem hz.1, hz.2⟩)
  obtain ⟨w, hw, he⟩ := h
  rw [P.graphTransition_eq R hz.1 hw.1 he]
  exact ⟨hw, he⟩

theorem graphTransition_bijOn {t : ℂ} (ht : t ≠ 0) {A : Set X}
    (hp : A ⊆ P.small) (hr : A ⊆ R.small) :
    BijOn (P.graphTransition R t) (P.graphOver t A) (R.graphOver t A) := by
  refine ⟨fun _ hz => (P.graphTransition_mem R ht hr hz).1, ?_, ?_⟩
  · intro z hz w hw he
    apply P.injOn_graphParam t hz.1 hw.1
    rw [← (P.graphTransition_mem R ht hr hz).2, he, (P.graphTransition_mem R ht hr hw).2]
  · intro w hw
    obtain ⟨hz, he⟩ := R.graphTransition_mem P ht hp hw
    exact ⟨_, hz, P.graphTransition_eq R hz.1 hw.1 he.symm⟩

variable [MeasurableSpace X]

/-- The full right hand measure in (4) on the chart before taking its
restriction to a stratum and multiplying by the normalization factor. -/
@[expose] def chartMeasure (a : I → ℝ) (t : ℂ) : Measure X :=
  ((volume.restrict (independentDomain P.p P.q (t / P.a))).withDensity
    (P.classDensity a t)).map (P.param t)

variable [BorelSpace X]

theorem measurableSet_graphOver (t : ℂ) {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (P.graphOver t A) := by
  have h := hA.preimage
    (continuousOn_iff_continuous_domRestrict.mp (P.continuousOn_graphParam t)).measurable
  rw [graphOver, ← Subtype.image_preimage_coe]
  exact (MeasurableEmbedding.subtypeVal (P.isOpen_graphDomain t).measurableSet).measurableSet_image' h

theorem chartMeasure_apply (a : I → ℝ) (t : ℂ) {A : Set X} (hA : MeasurableSet A) :
    P.chartMeasure a t A =
      ∫⁻ z in P.graphOver t A, P.classDensity a t ((flatten P.graphDim).symm z) := by
  have hd := (isOpen_independentDomain P.p P.q (t / P.a)).measurableSet
  have hm := (P.analytic_param t).continuousOn.aemeasurable (μ := volume) hd
  rw [chartMeasure, Measure.map_apply_of_aemeasurable
    (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hA, withDensity_apply',
    Measure.restrict_restrict' hd, inter_comm]
  exact ((measurePreserving_flatten_symm P.graphDim).setLIntegral_comp_preimage_emb
    (flatten P.graphDim).symm.toHomeomorph.measurableEmbedding (P.classDensity a t) _).symm

variable [Fintype I]

/-- Slicing the full chart measure along Li's chosen stratum gives
exactly the comparison measure appearing in `ClassBound`. -/
theorem classMeasure_eq_restrict (ρ : Finset I → ℝ) (a : I → ℝ) (t : ℂ) :
    P.classMeasure ρ a t = (P.chartMeasure a t).restrict (P.piece ρ) := by
  have hd := (isOpen_independentDomain P.p P.q (t / P.a)).measurableSet
  have hm := (P.analytic_param t).continuousOn.aemeasurable (μ := volume) hd
  ext A hA
  rw [classMeasure, Measure.map_apply_of_aemeasurable
    ((P.aemeasurable_classParam ρ t).mono_ac (withDensity_absolutelyContinuous _ _)) hA,
    withDensity_apply', Measure.restrict_restrict' (P.isOpen_classDomain ρ t).measurableSet,
    Measure.restrict_apply hA, chartMeasure, Measure.map_apply_of_aemeasurable
      (hm.mono_ac (withDensity_absolutelyContinuous _ _)) (hA.inter (P.isOpen_piece ρ).measurableSet),
    withDensity_apply', Measure.restrict_restrict' hd, preimage_inter, inter_assoc]
  congr 3
  ext z
  constructor
  · intro hz
    exact ⟨⟨⟨_, mem_ball_zero_iff.mpr hz.2.1, rfl⟩, hz.2.2⟩, P.classDomain_subset ρ t hz⟩
  · rintro ⟨⟨⟨w, hw, he⟩, hr⟩, hz⟩
    have hw' : w ∈ ball 0 1 :=
      ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1) hw
    have e := P.map.injOn (P.source (ball_subset_closedBall hw'))
      (P.source (ball_subset_closedBall hz.2)) he
    exact ⟨hz.1, e ▸ mem_ball_zero_iff.mp hw, hr⟩

end UniformSkoda.Snc.Family.Polydisc
