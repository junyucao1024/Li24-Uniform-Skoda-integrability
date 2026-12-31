module

public import UniformSkoda.Integration.ChangeMeasureChart
public import UniformSkoda.TestFunction.Volume

/-!
# Integrability and change of variables for the Hermitian fibre volume

Li §2.3, Proposition 2.4. An integrable density times the coordinate
restriction suffices. No measurability condition on the integrand away
from the chart is needed.
-/

public section
noncomputable section

open Set Filter MeasureTheory

namespace UniformSkoda.Snc.Family.AmbientMetric.IsVolumeAt

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    [MeasurableSpace X] [BorelSpace X]
    {G : S.AmbientMetric} {t : ℂ} {μ : Measure X}
    (hμ : G.IsVolumeAt t μ) (P : S.Polydisc)

include hμ

theorem restrict_graph :
    μ.restrict (P.graphParam t '' P.graphDomain t) = (G.volumeChart P t).measure :=
  VolumeChart.IsVolume.restrict_target hμ (G.volumeChart_mem P t)

/-- The chart carries null sets in both directions. This equivalence applies
also to predicates for which measurability has not been established. -/
theorem ae_graph_iff {p : X → Prop} :
    (∀ᵐ x ∂μ.restrict (P.graphParam t '' P.graphDomain t), p x) ↔
      ∀ᵐ z ∂MeasureTheory.volume.restrict (P.graphDomain t), p (P.graphParam t z) := by
  rw [hμ.restrict_graph P]
  exact (G.volumeChart P t).ae_measure_iff

theorem ae_graph (_ht : t ≠ 0) {p : X → Prop}
    (hp : ∀ᵐ z ∂MeasureTheory.volume.restrict (P.graphDomain t), p (P.graphParam t z)) :
    ∀ᵐ x ∂μ.restrict (P.graphParam t '' P.graphDomain t), p x :=
  (hμ.ae_graph_iff P).mpr hp

theorem integrableOn_graph_iff (F : X → ℝ) :
    IntegrableOn F (P.graphParam t '' P.graphDomain t) μ ↔
      IntegrableOn (fun z => G.graphDensity P t z * F (P.graphParam t z))
        (P.graphDomain t) MeasureTheory.volume := by
  rw [IntegrableOn, hμ.restrict_graph P, VolumeChart.integrable_measure_iff]
  apply integrable_congr
  filter_upwards [ae_restrict_mem (P.isOpen_graphDomain t).measurableSet] with z hz
  rw [G.volumeChart_norm_sq P hz, smul_eq_mul]
  rfl

theorem integral_graph (F : X → ℝ) :
    (∫ x in P.graphParam t '' P.graphDomain t, F x ∂μ) =
      ∫ z in P.graphDomain t, G.graphDensity P t z * F (P.graphParam t z) := by
  rw [hμ.restrict_graph P, VolumeChart.integral_measure]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (P.isOpen_graphDomain t).measurableSet] with z hz
  rw [G.volumeChart_norm_sq P hz, smul_eq_mul]
  rfl

/-- An a.e. version for tests whose support is only known modulo null sets. -/
theorem integrable_integral_graph_of_ae (F : X → ℝ)
    (hs : ∀ᵐ x ∂μ, x ∉ P.graphParam t '' P.graphDomain t → F x = 0)
    (hF : IntegrableOn (fun z => G.graphDensity P t z * F (P.graphParam t z))
      (P.graphDomain t) MeasureTheory.volume) :
    Integrable F μ ∧ (∫ x, F x ∂μ) =
      ∫ z in P.graphDomain t, G.graphDensity P t z * F (P.graphParam t z) := by
  have hm : MeasurableSet (P.graphParam t '' P.graphDomain t) :=
    (G.volumeChart P t).measurable_target
  have he : F =ᵐ[μ] (P.graphParam t '' P.graphDomain t).indicator F := by
    filter_upwards [hs] with x hx
    by_cases hx' : x ∈ P.graphParam t '' P.graphDomain t
    · exact (indicator_of_mem hx' F).symm
    · exact (hx hx').trans (indicator_of_notMem hx' F).symm
  rw [integrable_congr he, integrable_indicator_iff hm, hμ.integrableOn_graph_iff P,
    integral_congr_ae he, integral_indicator hm, hμ.integral_graph P]
  exact ⟨hF, rfl⟩

/-- A chart test may have arbitrary values off the fibre. -/
theorem integrable_integral_graph (_ht : t ≠ 0) (F : X → ℝ)
    (hs : ∀ x ∈ S.fibre t \ (P.graphParam t '' P.graphDomain t), F x = 0)
    (hF : IntegrableOn (fun z => G.graphDensity P t z * F (P.graphParam t z))
      (P.graphDomain t) MeasureTheory.volume) :
    Integrable F μ ∧ (∫ x, F x ∂μ) =
      ∫ z in P.graphDomain t, G.graphDensity P t z * F (P.graphParam t z) := by
  have hf : ∀ᵐ x ∂μ, x ∈ S.fibre t := ae_iff.mpr hμ.support
  exact hμ.integrable_integral_graph_of_ae P F (hf.mono fun x hx h => hs x ⟨hx, h⟩) hF

end UniformSkoda.Snc.Family.AmbientMetric.IsVolumeAt
