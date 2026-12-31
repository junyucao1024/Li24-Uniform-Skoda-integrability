module

public import UniformSkoda.Snc.StrataCover

/-!
# The measure inequality in Li §2.6, (4)

On the part of a fixed adapted chart in its own stratum, take ordinary
independent complex coordinates. The local comparison measure is the
pushforward of the monomial times the logarithmic density. Its domain
includes the strict radius constraint on the dependent coordinate.
We identify domination of measures with the test used in Theorem 2.9
and give criteria for checking it from densities with respect to volume.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family.Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] {d : ℕ} {S : Family E X I d}
    (P : S.Polydisc) (ρ : Finset I → ℝ) (a : I → ℝ)

/-- Independent coordinates of the part of the open stratum in the small chart. -/
@[expose] def classDomain (t : ℂ) : Set (LogSpace P.p P.q) :=
  {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / P.a) z‖ < 1 / ↑(2 : ℕ) ∧
    P.param t z ∈ S.region ρ P.labels}

/-- The density relative to ordinary Lebesgue volume in (4), without
the scalar depending on the base. -/
@[expose] def classDensity (t : ℂ) (z : LogSpace P.p P.q) : ℝ≥0∞ :=
  independentWeight (t / P.a) (a ∘ P.label) z * polarDensity z

theorem classDomain_subset (t : ℂ) :
    P.classDomain ρ t ⊆ independentDomain P.p P.q (t / P.a) := by
  intro z hz
  exact ⟨hz.1, mem_ball_zero_iff.mpr (hz.2.1.trans (by norm_num))⟩

theorem isOpen_classDomain (t : ℂ) : IsOpen (P.classDomain ρ t) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hd := (isOpen_independentDomain _ _ _).mem_nhds (P.classDomain_subset ρ t hz)
  have hn := (analyticAt_cartesianFibre (t / P.a) hz.1).continuousAt.norm.eventually
    (gt_mem_nhds hz.2.1)
  have hr := ((P.analytic_param t).continuousOn.continuousAt hd).eventually
    ((S.isOpen_region ρ P.labels).mem_nhds hz.2.2)
  filter_upwards [hd, hn, hr] with y hy hny hry
  exact ⟨hy.1, hny, hry⟩

theorem injOn_classDomain (t : ℂ) : InjOn (P.param t) (P.classDomain ρ t) := by
  intro z hz w hw he
  exact cartesianFibre_injective (t / P.a) (P.map.injOn
    (P.source (ball_subset_closedBall (P.classDomain_subset ρ t hz).2))
    (P.source (ball_subset_closedBall (P.classDomain_subset ρ t hw).2)) he)

/-- There are no multiplicities or extra regions in the comparison measure. -/
theorem image_classDomain {t : ℂ} (ht : t ≠ 0) :
    P.param t '' P.classDomain ρ t = S.fibre t ∩ P.piece ρ := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨P.param_mem t (P.classDomain_subset ρ t hz),
      ⟨_, mem_ball_zero_iff.mpr hz.2.1, rfl⟩, hz.2.2⟩
  · rintro ⟨hx, ⟨w, hw, rfl⟩, hr⟩
    have h1 : w ∈ ball 0 1 := ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1) hw
    change S.π (P.map w) = t at hx
    rw [P.equation _ (ball_subset_closedBall h1)] at hx
    have hprod : ∏ i, w.1 i = t / P.a := (eq_div_iff P.a_ne).mpr ((mul_comm _ _).trans hx)
    have hm : w ∈ cartesianFibre (t / P.a) '' independentDomain P.p P.q (t / P.a) := by
      rw [cartesianFibre_image_independentDomain _ _ (div_ne_zero ht P.a_ne)]
      exact ⟨h1, hprod⟩
    obtain ⟨z, hz, rfl⟩ := hm
    exact ⟨z, ⟨hz.1, mem_ball_zero_iff.mp hw, hr⟩, rfl⟩

omit [Fintype I] in
@[fun_prop] theorem measurable_classDensity (t : ℂ) : Measurable (P.classDensity a t) := by
  have hm : Measurable (cartesianFibre (p := P.p) (q := P.q) (t / P.a)) := by
    unfold cartesianFibre
    refine Measurable.prodMk (measurable_pi_iff.mpr ?_) measurable_snd
    rintro (_ | j) <;> dsimp <;> fun_prop
  unfold classDensity independentWeight
  fun_prop

variable [MeasurableSpace X]

/-- The right hand measure in (4) before multiplication by
`C / logLength t ^ S.exponent a`. -/
@[expose] def classMeasure (t : ℂ) : Measure X :=
  ((volume.restrict (P.classDomain ρ t)).withDensity (P.classDensity a t)).map (P.param t)

variable [BorelSpace X]

theorem aemeasurable_classParam (t : ℂ) :
    AEMeasurable (P.param t) (volume.restrict (P.classDomain ρ t)) :=
  ((P.analytic_param t).continuousOn.mono (P.classDomain_subset ρ t)).aemeasurable
    (P.isOpen_classDomain ρ t).measurableSet

/-- The comparison measure is supported on the prescribed local piece. -/
theorem classMeasure_compl (t : ℂ) :
    P.classMeasure ρ a t (S.fibre t ∩ P.piece ρ)ᶜ = 0 := by
  have hm : MeasurableSet (S.fibre t) := S.continuous.measurable (measurableSet_singleton _)
  rw [classMeasure, Measure.map_apply_of_aemeasurable
    ((P.aemeasurable_classParam ρ t).mono_ac (withDensity_absolutelyContinuous _ _))
    (hm.inter (P.isOpen_piece ρ).measurableSet).compl]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply' (P.isOpen_classDomain ρ t).measurableSet]
  apply measure_mono_null _ (measure_empty (μ := volume))
  intro z hz
  exact hz.1 ⟨P.param_mem t (P.classDomain_subset ρ t hz.2),
    ⟨_, mem_ball_zero_iff.mpr hz.2.2.1, rfl⟩, hz.2.2.2⟩

/-- Integral of a test function against the actual local comparison measure. -/
theorem lintegral_classMeasure (t : ℂ) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂P.classMeasure ρ a t) =
      ∫⁻ z in P.classDomain ρ t, P.classDensity a t z * f (P.param t z) := by
  have hp := P.aemeasurable_classParam ρ t
  rw [classMeasure, lintegral_map' hf.aemeasurable
    (hp.mono_ac (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀ (P.measurable_classDensity a t).aemeasurable
    (hf.comp_aemeasurable hp)

variable (μ : ℂ → Measure X)

/-- Li (4) is exactly an inequality of measures, with the same constant
as in the test formulation and the same punctured neighbourhood. -/
theorem stratumBound_iff_measure :
    P.StratumBound ρ a μ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        (μ t).restrict (S.fibre t ∩ P.piece ρ) ≤
          ENNReal.ofReal (C / logLength t ^ S.exponent a) • P.classMeasure ρ a t := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [h] with t ht
    refine Measure.le_iff.mpr fun A hA => ?_
    have hA' : Measurable (A.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hA
    rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
      lintegral_smul_measure, smul_eq_mul, P.lintegral_classMeasure ρ a t _ hA']
    exact ht _ hA'
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [h] with t ht
    intro f hf
    have hle := lintegral_mono' ht (le_refl f)
    rw [lintegral_smul_measure, smul_eq_mul, P.lintegral_classMeasure ρ a t f hf] at hle
    exact hle

/-- Comparison of two densities survives pushforward along the chart.
Almost everywhere measurability of the chart on the coordinate domain
suffices, even when the densities are unbounded. -/
theorem map_density_le_classMeasure (t : ℂ) {D : LogSpace P.p P.q → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ᵐ z ∂volume.restrict (P.classDomain ρ t), D z ≤ c * P.classDensity a t z) :
    ((volume.restrict (P.classDomain ρ t)).withDensity D).map (P.param t) ≤
      c • P.classMeasure ρ a t := by
  have hp (F : LogSpace P.p P.q → ℝ≥0∞) :=
    (P.aemeasurable_classParam ρ t).mono_ac (withDensity_absolutelyContinuous _ F)
  have hle : D ≤ᵐ[volume.restrict (P.classDomain ρ t)] c • P.classDensity a t := h
  rw [classMeasure, ← Measure.map_smul c (hp _), ← withDensity_smul c (P.measurable_classDensity a t)]
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.map_apply_of_aemeasurable (hp D) hA, Measure.map_apply_of_aemeasurable (hp _) hA]
  exact withDensity_mono hle _

variable (D : ℂ → LogSpace P.p P.q → ℝ≥0∞)

/-- It suffices that the measure on the piece is dominated by the
pushforward of a density satisfying (4) Lebesgue almost everywhere. -/
theorem stratumBound_of_le_density_ae
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      (μ t).restrict (S.fibre t ∩ P.piece ρ) ≤
        ((volume.restrict (P.classDomain ρ t)).withDensity (D t)).map (P.param t) ∧
      ∀ᵐ z ∂volume.restrict (P.classDomain ρ t),
        D t z ≤ ENNReal.ofReal (C / logLength t ^ S.exponent a) * P.classDensity a t z) :
    P.StratumBound ρ a μ := by
  obtain ⟨C, hC, h⟩ := h
  refine (P.stratumBound_iff_measure ρ a μ).mpr ⟨C, hC, ?_⟩
  filter_upwards [h] with t ht
  exact ht.1.trans (P.map_density_le_classMeasure ρ a t ht.2)

/-- The usual density criterion for (4), allowing an almost everywhere
bound on the independent coordinate domain. -/
theorem stratumBound_of_density_ae
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      (μ t).restrict (S.fibre t ∩ P.piece ρ) =
        ((volume.restrict (P.classDomain ρ t)).withDensity (D t)).map (P.param t) ∧
      ∀ᵐ z ∂volume.restrict (P.classDomain ρ t),
        D t z ≤ ENNReal.ofReal (C / logLength t ^ S.exponent a) * P.classDensity a t z) :
    P.StratumBound ρ a μ := by
  obtain ⟨C, hC, h⟩ := h
  refine P.stratumBound_of_le_density_ae ρ a μ D ⟨C, hC, ?_⟩
  filter_upwards [h] with t ht
  exact ⟨ht.1.le, ht.2⟩

/-- The pointwise density criterion for (4). -/
theorem stratumBound_of_density
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      (μ t).restrict (S.fibre t ∩ P.piece ρ) =
        ((volume.restrict (P.classDomain ρ t)).withDensity (D t)).map (P.param t) ∧
      ∀ z ∈ P.classDomain ρ t,
        D t z ≤ ENNReal.ofReal (C / logLength t ^ S.exponent a) * P.classDensity a t z) :
    P.StratumBound ρ a μ := by
  obtain ⟨C, hC, h⟩ := h
  refine P.stratumBound_of_density_ae ρ a μ D ⟨C, hC, ?_⟩
  filter_upwards [h] with t ht
  exact ⟨ht.1, (ae_restrict_mem (P.isOpen_classDomain ρ t).measurableSet).mono ht.2⟩

end UniformSkoda.Snc.Family.Polydisc
