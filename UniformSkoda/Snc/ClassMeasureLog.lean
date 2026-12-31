module

public import UniformSkoda.Snc.ClassMeasure
public import UniformSkoda.ScaleAverageGeometry

/-!
# The density in Li (4) relative to logarithmic volume

When the reference measure is logarithmic volume, the comparison
density consists only of the monomial in all the branch coordinates.
The statements apply to a fixed open stratum piece without choosing
an extension of the chart beyond that piece.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

@[fun_prop] theorem measurable_independentWeight {p q : ℕ} (s : ℂ)
    (a : Option (Fin p) → ℝ) : Measurable (independentWeight (q := q) s a) := by
  have hm : Measurable (cartesianFibre (p := p) (q := q) s) := by
    unfold cartesianFibre
    refine Measurable.prodMk (measurable_pi_iff.mpr ?_) measurable_snd
    rintro (_ | j) <;> dsimp <;> fun_prop
  unfold independentWeight
  fun_prop

namespace Snc.Family.Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] {d : ℕ} {S : Family E X I d}
    (P : S.Polydisc) (ρ : Finset I → ℝ) (a : I → ℝ) [MeasurableSpace X]

/-- The two expressions for the measure in (4) agree exactly in the
Lebesgue convention used for the independent complex coordinates. -/
theorem classMeasure_eq_logMeasure (t : ℂ) :
    P.classMeasure ρ a t =
      (((logMeasure P.p P.q).restrict (P.classDomain ρ t)).withDensity
        (independentWeight (t / P.a) (a ∘ P.label))).map (P.param t) := by
  rw [classMeasure, logMeasure, restrict_withDensity (P.isOpen_classDomain ρ t).measurableSet,
    ← withDensity_mul _ measurable_polarDensity (measurable_independentWeight _ _), mul_comm]
  rfl

variable [BorelSpace X]

/-- A sufficient condition directly in the notation of (4), for an
arbitrary density relative to the logarithmic measure. -/
theorem stratumBound_of_logDensity_ae (μ : ℂ → Measure X) (D : ℂ → LogSpace P.p P.q → ℝ≥0∞)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      (μ t).restrict (S.fibre t ∩ P.piece ρ) =
        (((logMeasure P.p P.q).restrict (P.classDomain ρ t)).withDensity (D t)).map (P.param t) ∧
      ∀ᵐ z ∂(logMeasure P.p P.q).restrict (P.classDomain ρ t),
        D t z ≤ ENNReal.ofReal (C / logLength t ^ S.exponent a) *
          independentWeight (t / P.a) (a ∘ P.label) z) :
    P.StratumBound ρ a μ := by
  obtain ⟨C, hC, h⟩ := h
  refine (P.stratumBound_iff_measure ρ a μ).mpr ⟨C, hC, ?_⟩
  filter_upwards [h] with t ht
  let ν := (logMeasure P.p P.q).restrict (P.classDomain ρ t)
  have hν : ν ≪ volume.restrict (P.classDomain ρ t) := by
    rw [show ν = _ from restrict_withDensity (P.isOpen_classDomain ρ t).measurableSet polarDensity]
    exact withDensity_absolutelyContinuous _ _
  have hp (F : LogSpace P.p P.q → ℝ≥0∞) :=
    ((P.aemeasurable_classParam ρ t).mono_ac hν).mono_ac (withDensity_absolutelyContinuous _ F)
  have hle : D t ≤ᵐ[ν] ENNReal.ofReal (C / logLength t ^ S.exponent a) •
      independentWeight (t / P.a) (a ∘ P.label) := ht.2
  rw [ht.1, P.classMeasure_eq_logMeasure, ← Measure.map_smul _ (hp _),
    ← withDensity_smul _ (measurable_independentWeight _ _)]
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.map_apply_of_aemeasurable (hp (D t)) hA, Measure.map_apply_of_aemeasurable (hp _) hA]
  exact withDensity_mono hle _

/-- Pointwise version of the logarithmic density criterion. -/
theorem stratumBound_of_logDensity (μ : ℂ → Measure X) (D : ℂ → LogSpace P.p P.q → ℝ≥0∞)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      (μ t).restrict (S.fibre t ∩ P.piece ρ) =
        (((logMeasure P.p P.q).restrict (P.classDomain ρ t)).withDensity (D t)).map (P.param t) ∧
      ∀ z ∈ P.classDomain ρ t,
        D t z ≤ ENNReal.ofReal (C / logLength t ^ S.exponent a) *
          independentWeight (t / P.a) (a ∘ P.label) z) :
    P.StratumBound ρ a μ := by
  obtain ⟨C, hC, h⟩ := h
  refine P.stratumBound_of_logDensity_ae ρ a μ D ⟨C, hC, ?_⟩
  filter_upwards [h] with t ht
  exact ⟨ht.1, (ae_restrict_mem (P.isOpen_classDomain ρ t).measurableSet).mono ht.2⟩

end Snc.Family.Polydisc
end UniformSkoda
