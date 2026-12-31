module

public import UniformSkoda.TestFunction.VolumeDensity
public import UniformSkoda.Transport

/-!
# Gluing the Hermitian volume on the punctured family

The adapted polydiscs cover a neighbourhood of the central fibre.
Properness yields a uniform punctured neighbourhood of the parameter
on which all fibres are compact and covered. The chartwise Jacobian
identity then gives a unique measure, with a change of variables
formula on arbitrary measurable subsets in the original coordinates.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family.AmbientMetric

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (G : S.AmbientMetric)

/-- All adapted charts, with no restriction on the number of branches. -/
@[expose] def volumeCharts (t : ℂ) : Set (VolumeChart X (d - 1)) :=
  range fun P : S.Polydisc => G.volumeChart P t

theorem volumeChart_mem (P : S.Polydisc) (t : ℂ) :
    G.volumeChart P t ∈ G.volumeCharts t :=
  mem_range_self P

theorem volumeAtlas {t : ℂ} (ht : t ≠ 0)
    (hcover : S.fibre t ⊆ ⋃ P : S.Polydisc, P.map '' ball 0 1) :
    VolumeChart.Atlas (S.fibre t) (G.volumeCharts t) := by
  constructor
  · rintro _ ⟨P, rfl⟩ _ hz
    exact P.graphParam_mem hz
  · rintro _ ⟨P, rfl⟩
    exact P.graph_image_open ht
  · intro x hx
    obtain ⟨P, hP⟩ := mem_iUnion.mp (hcover hx)
    refine ⟨_, G.volumeChart_mem P t, ?_⟩
    change x ∈ P.graphParam t '' P.graphDomain t
    rw [P.graph_target ht]
    exact ⟨hx, hP⟩
  · rintro _ ⟨P, rfl⟩ _ ⟨R, rfl⟩
    exact G.volumeChart_compatible P R ht

theorem eventually_volumeAtlas :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), VolumeChart.Atlas (S.fibre t) (G.volumeCharts t) := by
  have ho : IsOpen (⋃ P : S.Polydisc, P.map '' ball 0 1) :=
    isOpen_iUnion fun P => P.map.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans P.source)
  have hc : S.model.fibre 0 ⊆ ⋃ P : S.Polydisc, P.map '' ball 0 1 := by
    intro x hx
    obtain ⟨P, _, rfl⟩ := S.exists_framed hx
    exact mem_iUnion.mpr ⟨P, mem_image_of_mem _ (mem_ball_self zero_lt_one)⟩
  filter_upwards [(S.model.eventually_subset_of_central ho hc).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
  exact G.volumeAtlas ht' ht

/-- Top-wedge density in the ordinary independent variables, before
putting them in a common coordinate space. -/
@[expose] def paramDensity (P : S.Polydisc) (t : ℂ) (z : LogSpace P.p P.q) : ℝ :=
  G.graphDensity P t (flatten P.graphDim z)

theorem paramDensity_pos (P : S.Polydisc) (t : ℂ) {z}
    (hz : z ∈ independentDomain P.p P.q (t / P.a)) : 0 < G.paramDensity P t z := by
  apply G.graphDensity_pos
  simpa only [Polydisc.graphDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]

theorem continuousOn_paramDensity (P : S.Polydisc) (t : ℂ) :
    ContinuousOn (G.paramDensity P t) (independentDomain P.p P.q (t / P.a)) := by
  refine (G.continuousOn_graphDensity P t).comp
    (flatten P.graphDim).continuous.continuousOn ?_
  intro z hz
  simpa only [Polydisc.graphDomain, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]

variable [MeasurableSpace X]

/-- The measure vanishes off the fibre and obeys the chart formulas
on every adapted polydisc, including those outside a finite subcover. -/
@[expose] def IsVolumeAt (t : ℂ) (μ : Measure X) : Prop :=
  VolumeChart.IsVolume (S.fibre t) (G.volumeCharts t) μ

namespace IsVolumeAt

variable {G} {t : ℂ} {μ : Measure X} (hμ : G.IsVolumeAt t μ)

include hμ

theorem support : μ (S.fibre t)ᶜ = 0 :=
  VolumeChart.IsVolume.support hμ

theorem restrict_fibre : μ.restrict (S.fibre t) = μ :=
  VolumeChart.IsVolume.restrict_self hμ

/-- Formula for arbitrary Borel subdomains in the unflattened coordinates. -/
theorem lintegral (P : S.Polydisc) {V : Set (LogSpace P.p P.q)}
    (hV : MeasurableSet V) (hs : V ⊆ independentDomain P.p P.q (t / P.a))
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in P.param t '' V, f x ∂μ) =
      ∫⁻ z in V, ENNReal.ofReal (G.paramDensity P t z) * f (P.param t z) := by
  let e := (flatten P.graphDim).symm
  have he : P.param t '' V = (G.volumeChart P t).map '' (e ⁻¹' V) := by
    change _ = (P.param t ∘ e) '' (e ⁻¹' V)
    rw [image_comp, e.surjective.image_preimage]
  have hm := hV.preimage e.continuous.measurable
  have hs' : e ⁻¹' V ⊆ (G.volumeChart P t).U := preimage_mono hs
  rw [he, VolumeChart.IsVolume.integral hμ _ (G.volumeChart_mem P t) _ hm hs' f hf]
  refine Eq.trans ?_ ((measurePreserving_flatten_symm P.graphDim).setLIntegral_comp_preimage_emb
    e.toHomeomorph.measurableEmbedding
    (fun z => ENNReal.ofReal (G.paramDensity P t z) * f (P.param t z)) V)
  refine setLIntegral_congr_fun hm fun z hz => ?_
  rw [G.volumeChart_norm_sq P (hs' hz)]
  simp only [paramDensity, ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem measure_image (P : S.Polydisc) {V : Set (LogSpace P.p P.q)}
    (hV : MeasurableSet V) (hs : V ⊆ independentDomain P.p P.q (t / P.a)) :
    μ (P.param t '' V) = ∫⁻ z in V, ENNReal.ofReal (G.paramDensity P t z) := by
  simpa using hμ.lintegral P hV hs (fun _ => 1) measurable_const

theorem mass_lt_top (ha : VolumeChart.Atlas (S.fibre t) (G.volumeCharts t))
    (hc : IsCompact (S.fibre t)) : μ univ < ⊤ :=
  VolumeChart.IsVolume.mass_lt_top hμ ha hc

theorem mass (ha : VolumeChart.Atlas (S.fibre t) (G.volumeCharts t))
    (hc : IsCompact (S.fibre t)) (hne : (S.fibre t).Nonempty) :
    0 < μ univ ∧ μ univ < ⊤ :=
  VolumeChart.IsVolume.mass hμ ha hc hne

variable [BorelSpace X]

/-- Equality of measures on each graph patch, using the given
matrix field and ordinary Lebesgue measure on its independent variables. -/
theorem restrict_param (P : S.Polydisc) {V : Set (LogSpace P.p P.q)}
    (hV : MeasurableSet V) (hs : V ⊆ independentDomain P.p P.q (t / P.a)) :
    μ.restrict (P.param t '' V) =
      ((volume.restrict V).withDensity fun z => ENNReal.ofReal (G.paramDensity P t z)).map
        (P.param t) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hm : AEMeasurable (P.param t) (volume.restrict V) :=
    ((P.analytic_param t).continuousOn.mono hs).aemeasurable hV
  have hd : AEMeasurable (fun z => ENNReal.ofReal (G.paramDensity P t z)) (volume.restrict V) :=
    (((G.continuousOn_paramDensity P t).mono hs).aemeasurable hV).ennreal_ofReal
  rw [hμ.lintegral P hV hs f hf,
    lintegral_map' hf.aemeasurable (hm.mono_ac (withDensity_absolutelyContinuous _ _))]
  exact (lintegral_withDensity_eq_lintegral_mul₀ hd (hf.comp_aemeasurable hm)).symm

end IsVolumeAt

variable [BorelSpace X]

theorem eventually_existsUnique_volume :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃! μ : Measure X, G.IsVolumeAt t μ := by
  filter_upwards [G.eventually_volumeAtlas, S.model.eventually_isCompact_fibre]
    with t ha hc
  exact ha.existsUnique_volume hc

end UniformSkoda.Snc.Family.AmbientMetric
