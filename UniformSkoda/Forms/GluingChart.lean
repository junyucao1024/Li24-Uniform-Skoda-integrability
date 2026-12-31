module

public import UniformSkoda.TransportMultiplicity
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-!
# Volume from holomorphic charts

Li §1, (2). On each smooth fibre a nonvanishing relative form determines
a density in ordinary complex coordinates. The local measure is its
pushforward to the total space. The real Jacobian formula makes these
measures agree on overlaps, even when the chart images have empty interior
in the total space.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace UniformSkoda

/-- Local coordinates and the coefficient of a nonvanishing holomorphic
volume form. Continuity suffices for the measure construction. -/
structure VolumeChart (Y : Type*) [TopologicalSpace Y] (n : ℕ) where
  /-- Coordinate domain. -/
  U : Set (Fin n → ℂ)
  isOpen : IsOpen U
  /-- Parametrization of the corresponding piece of the fibre. -/
  map : (Fin n → ℂ) → Y
  continuous : ContinuousOn map U
  inj : InjOn map U
  /-- Coefficient of the relative form in these coordinates. -/
  g : (Fin n → ℂ) → ℂ
  continuous_g : ContinuousOn g U
  ne : ∀ z ∈ U, g z ≠ 0

namespace VolumeChart

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ}

/-- The image of the chart in the total space. -/
@[expose] def target (c : VolumeChart Y n) : Set Y := c.map '' c.U

/-- Domain of the transition from the first chart to the second. -/
@[expose] def overlap (c d : VolumeChart Y n) : Set (Fin n → ℂ) :=
  c.U ∩ c.map ⁻¹' d.target

/-- Compatibility on an overlap, including the real Jacobian of the
holomorphic coordinate transition. -/
@[expose] def Compatible (c d : VolumeChart Y n) : Prop :=
  ∃ φ : (Fin n → ℂ) → (Fin n → ℂ), ∀ z ∈ c.overlap d,
    φ z ∈ d.U ∧ d.map (φ z) = c.map z ∧ DifferentiableAt ℂ φ z ∧
    ‖c.g z‖ ^ 2 = ‖d.g (φ z)‖ ^ 2 * |(fderiv ℝ φ z).det|

/-- A covering by compatible charts on a fixed fibre. Openness is relative
to the fibre and is required on every open subdomain. -/
structure Atlas (K : Set Y) (s : Set (VolumeChart Y n)) : Prop where
  maps : ∀ c ∈ s, MapsTo c.map c.U K
  opens : ∀ c ∈ s, ∀ V, IsOpen V → V ⊆ c.U → ∃ W, IsOpen W ∧ c.map '' V = K ∩ W
  cover : ∀ y ∈ K, ∃ c ∈ s, y ∈ c.map '' c.U
  compatible : ∀ c ∈ s, ∀ d ∈ s, c.Compatible d

/-- The local density with the same Euclidean volume convention on all
charts of a fixed dimension. -/
@[expose] def density (c : VolumeChart Y n) (z : Fin n → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖c.g z‖ ^ 2)

theorem density_pos (c : VolumeChart Y n) {z} (hz : z ∈ c.U) : 0 < c.density z :=
  ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (c.ne _ hz)))

theorem density_aemeasurable (c : VolumeChart Y n) :
    AEMeasurable c.density (volume.restrict c.U) :=
  ((c.continuous_g.norm.pow 2).aemeasurable c.isOpen.measurableSet).ennreal_ofReal

variable [MeasurableSpace Y]

/-- The unnormalized measure induced by one chart. -/
@[expose] def measure (c : VolumeChart Y n) : Measure Y :=
  ((volume.restrict c.U).withDensity c.density).map c.map

/-- The volume measure in Li (2) before division by its total mass. -/
structure IsVolume (K : Set Y) (s : Set (VolumeChart Y n)) (μ : Measure Y) : Prop where
  support : μ Kᶜ = 0
  integral : ∀ c ∈ s, ∀ V, MeasurableSet V → V ⊆ c.U →
    ∀ f : Y → ℝ≥0∞, Measurable f →
      (∫⁻ y in c.map '' V, f y ∂μ) =
        ∫⁻ z in V, ENNReal.ofReal (‖c.g z‖ ^ 2) * f (c.map z)

variable [BorelSpace Y]

theorem lintegral_measure (c : VolumeChart Y n) (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y ∂c.measure) = ∫⁻ z in c.U, c.density z * f (c.map z) := by
  have hm : AEMeasurable c.map (volume.restrict c.U) :=
    c.continuous.aemeasurable c.isOpen.measurableSet
  rw [measure, lintegral_map' hf.aemeasurable (hm.mono_ac (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀ c.density_aemeasurable
    (hf.comp_aemeasurable hm)

variable [T2Space Y]

theorem measurableEmbedding (c : VolumeChart Y n) :
    MeasurableEmbedding (c.U.domRestrict c.map) := by
  let := c.isOpen.polishSpace
  exact (continuousOn_iff_continuous_domRestrict.mp c.continuous).measurableEmbedding
    (injOn_iff_injective.mp c.inj)

theorem measurable_target (c : VolumeChart Y n) : MeasurableSet c.target := by
  rw [target, ← range_domRestrict]
  exact c.measurableEmbedding.measurableSet_range

theorem measurable_overlap (c d : VolumeChart Y n) : MeasurableSet (c.overlap d) := by
  have hm := d.measurable_target.preimage c.measurableEmbedding.measurable
  have he := (MeasurableEmbedding.subtypeVal c.isOpen.measurableSet).measurableSet_image' hm
  rw [overlap, ← Subtype.image_preimage_coe]
  exact he

theorem restrict_measure_target (c : VolumeChart Y n) : c.measure.restrict c.target = c.measure := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [← lintegral_indicator c.measurable_target, c.lintegral_measure _ (hf.indicator c.measurable_target),
    c.lintegral_measure f hf]
  exact setLIntegral_congr_fun c.isOpen.measurableSet fun z hz => by
    rw [indicator_of_mem (show c.map z ∈ c.target from mem_image_of_mem _ hz)]

theorem lintegral_image (c : VolumeChart Y n) {V} (hV : MeasurableSet V) (hs : V ⊆ c.U)
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in c.map '' V, f y ∂c.measure) = ∫⁻ z in V, c.density z * f (c.map z) := by
  refine lintegral_image_injective_patch c.isOpen.measurableSet c.measurableEmbedding
    ?_ hV hs f hf
  intro k hk
  rw [← target, c.restrict_measure_target, c.lintegral_measure k hk]

theorem lintegral_overlap (c d : VolumeChart Y n) (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in d.target, f y ∂c.measure) =
      ∫⁻ z in c.overlap d, c.density z * f (c.map z) := by
  have him : c.map '' c.overlap d = d.target ∩ c.target :=
    (image_inter_preimage _ _ _).trans (inter_comm _ _)
  rw [← c.lintegral_image (c.measurable_overlap d) inter_subset_left f hf, him,
    ← Measure.restrict_restrict d.measurable_target, c.restrict_measure_target]

variable {c d : VolumeChart Y n}

/-- The real change of variables proves agreement of chart measures on
their overlap. No global measure on the fibre is used in this step. -/
theorem Compatible.restrict_eq (h : c.Compatible d) :
    c.measure.restrict d.target = d.measure.restrict c.target := by
  obtain ⟨φ, hφ⟩ := h
  have hi : InjOn φ (c.overlap d) := by
    intro z hz w hw he
    exact c.inj hz.1 hw.1 ((hφ z hz).2.1.symm.trans
      ((congrArg d.map he).trans (hφ w hw).2.1))
  have he : φ '' c.overlap d = d.overlap c := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(hφ w hw).1, w, hw.1, (hφ w hw).2.1.symm⟩
    · rintro ⟨hz, w, hw, hwe⟩
      have hm : w ∈ c.overlap d := ⟨hw, z, hz, hwe.symm⟩
      exact ⟨w, hm, d.inj (hφ w hm).1 hz ((hφ w hm).2.1.trans hwe)⟩
  have hd (z) (hz : z ∈ c.overlap d) :
      HasFDerivWithinAt φ (fderiv ℝ φ z) (c.overlap d) z :=
    ((hφ z hz).2.2.1.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [c.lintegral_overlap d f hf, d.lintegral_overlap c f hf, ← he,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (c.measurable_overlap d) hd hi]
  refine setLIntegral_congr_fun (c.measurable_overlap d) fun z hz => ?_
  rw [density, density, (hφ z hz).2.2.2, ENNReal.ofReal_mul (sq_nonneg _), (hφ z hz).2.1]
  ac_rfl

end VolumeChart
end UniformSkoda
