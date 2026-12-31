module

public import UniformSkoda.Forms.Gluing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Bochner integrals in a volume chart

Li §2.3, Proposition 2.4. The parametrization is a measurable embedding
on its open domain. Passing to that subtype allows arbitrary functions in
the integrability equivalence and arbitrary predicates in the a.e. equivalence.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace UniformSkoda.VolumeChart

variable {X : Type*} [TopologicalSpace X] {n : ℕ} (c : VolumeChart X n)

/-- The coordinate measure before applying the parametrization. -/
@[expose] def coordinateMeasure (c : VolumeChart X n) : Measure (Fin n → ℂ) :=
  (volume.restrict c.U).withDensity c.density

theorem coordinateMeasure_mem : ∀ᵐ z ∂c.coordinateMeasure, z ∈ c.U := by
  apply (ae_withDensity_iff' c.density_aemeasurable).mpr
  exact (ae_restrict_mem c.isOpen.measurableSet).mono fun _ hz _ => hz

theorem coordinateMeasure_map_val :
    (c.coordinateMeasure.comap (Subtype.val : c.U → _)).map Subtype.val = c.coordinateMeasure :=
  (measurePreserving_subtypeVal c.isOpen.measurableSet).map_eq.trans
    (Measure.restrict_eq_self_of_ae_mem c.coordinateMeasure_mem)

variable [MeasurableSpace X] [BorelSpace X]

/-- Using the subtype avoids any condition on the chart map outside its domain. -/
theorem measure_eq_map_domRestrict :
    c.measure = (c.coordinateMeasure.comap (Subtype.val : c.U → _)).map
      (c.U.domRestrict c.map) := by
  have hm : AEMeasurable c.map
      ((c.coordinateMeasure.comap (Subtype.val : c.U → _)).map Subtype.val) := by
    rw [c.coordinateMeasure_map_val]
    exact (c.continuous.aemeasurable c.isOpen.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have he := hm.map_map_of_aemeasurable measurable_subtypeVal.aemeasurable
  rw [c.coordinateMeasure_map_val] at he
  exact he

variable [T2Space X]

theorem ae_measure_iff {p : X → Prop} :
    (∀ᵐ x ∂c.measure, p x) ↔ ∀ᵐ z ∂volume.restrict c.U, p (c.map z) := by
  rw [c.measure_eq_map_domRestrict, c.measurableEmbedding.ae_map_iff]
  have he := (MeasurableEmbedding.subtypeVal c.isOpen.measurableSet).ae_map_iff
    (μ := c.coordinateMeasure.comap (Subtype.val : c.U → _)) (p := fun z => p (c.map z))
  rw [c.coordinateMeasure_map_val] at he
  refine he.symm.trans ((ae_withDensity_iff' c.density_aemeasurable).trans ?_)
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem c.isOpen.measurableSet] with z hz hmem
    exact hz (c.density_pos hmem).ne'
  · exact fun h => h.mono fun _ hz _ => hz

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem integrable_measure_iff (F : X → V) :
    Integrable F c.measure ↔
      IntegrableOn (fun z => ‖c.g z‖ ^ 2 • F (c.map z)) c.U volume := by
  rw [c.measure_eq_map_domRestrict, c.measurableEmbedding.integrable_map_iff]
  have he := (MeasurableEmbedding.subtypeVal c.isOpen.measurableSet).integrable_map_iff
    (μ := c.coordinateMeasure.comap (Subtype.val : c.U → _)) (g := F ∘ c.map)
  rw [c.coordinateMeasure_map_val] at he
  refine he.symm.trans ?_
  have hfin : ∀ᵐ z ∂volume.restrict c.U, c.density z < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [coordinateMeasure, integrable_withDensity_iff_integrable_smul₀' c.density_aemeasurable hfin]
  simp only [density, ENNReal.toReal_ofReal (sq_nonneg _), Function.comp_apply, IntegrableOn]

theorem integral_measure (F : X → V) :
    (∫ x, F x ∂c.measure) = ∫ z in c.U, ‖c.g z‖ ^ 2 • F (c.map z) := by
  rw [c.measure_eq_map_domRestrict, c.measurableEmbedding.integral_map]
  have he := (MeasurableEmbedding.subtypeVal c.isOpen.measurableSet).integral_map
    (μ := c.coordinateMeasure.comap (Subtype.val : c.U → _)) (F ∘ c.map)
  rw [c.coordinateMeasure_map_val] at he
  refine he.symm.trans ?_
  have hfin : ∀ᵐ z ∂volume.restrict c.U, c.density z < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [coordinateMeasure, integral_withDensity_eq_integral_toReal_smul₀ c.density_aemeasurable hfin]
  simp only [density, ENNReal.toReal_ofReal (sq_nonneg _), Function.comp_apply]

end UniformSkoda.VolumeChart
