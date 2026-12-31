module

public import UniformSkoda.Snc.ChartLower
public import UniformSkoda.Snc.ChartMass
public import UniformSkoda.Snc.ChartPositive
public import UniformSkoda.WeightedNormalize

/-!
# The normalization in Li's class of measures

Li §2.6, (4). A chart attaining the maximal number of zero orders
provides the matching lower bound on mass. On every system of pieces
covering the small nonzero fibres, the largest measure with local
constant one thus has mass comparable to one. Its normalization has full
support, and domination by a constant multiple of this probability
characterizes the class. No potential or Skoda estimate enters this proof.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    {d : ℕ} {S : Family E X I d} {s : Finset S.Polydisc} {ρ : Finset I → ℝ}
    {a : I → ℝ} {t : ℂ} {μ : ∀ t : ℂ, Measure (S.fibre t)}

/-- The greatest measure with constant one charges every nonempty
open set in the fibre. The weights can be arbitrary real numbers. -/
theorem classMajorant_openPos (ht : t ≠ 0) (hL : 0 < logLength t)
    (hcov : S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ) (a : I → ℝ) :
    (S.classMajorant ρ s a t).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x, hx⟩ := hne
  obtain ⟨P, _, hp⟩ := mem_iUnion₂.mp (hcov x.property)
  obtain ⟨K, _, hK⟩ := P.chartMeasure_le_majorant a s
  have h : 0 < (P.chartMeasure a t).restrict P.small V := by
    rw [Measure.restrict_apply hV.measurableSet, inter_comm]
    exact P.chartMeasure_pos a ht hV ⟨x.val, x.property, hp.1, hx⟩
  have h' := h.trans_le (hK ρ t ht hL V)
  rw [smul_apply, smul_eq_mul, (S.measurableEmbedding_fibre t).map_apply] at h'
  exact right_ne_zero_of_mul h'.ne'

/-- The logarithmic order in (4) is attained. No choice of the tubular
radii can diminish this lower bound for the majorant. -/
theorem classMajorant_lower (S : Family E X I d) (s : Finset S.Polydisc)
    (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ ρ, ENNReal.ofReal c ≤ S.classMajorant ρ s a t univ := by
  obtain ⟨P, b, hb, hP⟩ := S.exists_chartMeasure_lower ha hz
  obtain ⟨K, hk, hK⟩ := P.chartMeasure_le_majorant a s
  refine ⟨b / K, div_pos hb hk, ?_⟩
  filter_upwards [hP, self_mem_nhdsWithin, tendsto_logLength.eventually (eventually_gt_atTop 0)]
    with t hm ht hL
  intro ρ
  have h := hK ρ t ht hL univ
  rw [Measure.restrict_apply_univ, smul_apply, smul_eq_mul, (S.measurableEmbedding_fibre t).map_apply,
    preimage_univ] at h
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (show
      0 < K * logLength t ^ S.exponent a by positivity)).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (by positivity),
    show K * logLength t ^ S.exponent a * (b / K) = b * logLength t ^ S.exponent a by field_simp]
  exact hm.trans h

/-- Both constants are uniform in the fibre parameter. -/
theorem classMajorant_mass (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal c ≤ S.classMajorant ρ s a t univ ∧
      S.classMajorant ρ s a t univ ≤ ENNReal.ofReal C := by
  obtain ⟨c, hc, hlow⟩ := S.classMajorant_lower s ha hz
  obtain ⟨δ, C, hδ, hC, hupp⟩ := classBound_majorant.mass ha hcov
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [hlow, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with t hl ht hδt
  exact ⟨hl ρ, hupp t (norm_pos_iff.mpr ht) (mem_ball_zero_iff.mp hδt)⟩

/-- A reference probability on small fibres associated to the orders
and a choice of covering. It is defined at every parameter by the same
normalization convention as in (2). -/
@[expose] def classProbability (S : Family E X I d) (ρ : Finset I → ℝ)
    (s : Finset S.Polydisc) (a : I → ℝ) (t : ℂ) : Measure (S.fibre t) :=
  normalizedMeasure (S.classMajorant ρ s a t)

theorem classProbability_full (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsProbabilityMeasure (S.classProbability ρ s a t) ∧
      (S.classProbability ρ s a t).IsOpenPosMeasure := by
  obtain ⟨_, _, hc, _, hm⟩ := classMajorant_mass hcov ha hz
  filter_upwards [hm, hcov, self_mem_nhdsWithin, tendsto_logLength.eventually
    (eventually_gt_atTop 0)] with t h ht ht0 hL
  have hf := h.2.trans_lt ENNReal.ofReal_lt_top
  have hp := (ENNReal.ofReal_pos.mpr hc).trans_le h.1
  have := classMajorant_openPos ht0 hL ht a
  refine ⟨normalizedMeasure_probability hp hf, ⟨fun U ho hu => ?_⟩⟩
  rw [classProbability, normalizedMeasure, smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hf.ne) (ho.measure_pos _ hu).ne'

private theorem smul_measure_mono {Y : Type*} [MeasurableSpace Y] {ν η : Measure Y}
    {c d : ℝ≥0∞} (hcd : c ≤ d) (h : ν ≤ η) : c • ν ≤ d • η := by
  refine Measure.le_iff.mpr fun A _ => ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul' hcd (h A)

theorem classAt_iff_le_majorant {ν : Measure (S.fibre t)} {C : ℝ} (hC : 0 < C) :
    S.ClassAt ρ s a t C ν ↔ ν ≤ ENNReal.ofReal C • S.classMajorant ρ s a t := by
  refine ⟨fun h => h.le_smul_majorant hC, fun h P hp => ?_⟩
  have h' := Measure.restrict_mono (show Subtype.val ⁻¹' P.piece ρ ⊆
    (Subtype.val : S.fibre t → X) ⁻¹' P.piece ρ from Subset.rfl) h
  rw [Measure.restrict_smul] at h'
  have hc : ENNReal.ofReal (C / logLength t ^ S.exponent a) =
      ENNReal.ofReal C * ENNReal.ofReal (1 / logLength t ^ S.exponent a) := by
    rw [← ENNReal.ofReal_mul hC.le, ← mul_div_assoc, mul_one]
  rw [hc, ← smul_smul]
  exact h'.trans (smul_measure_mono le_rfl (classAt_majorant P hp))

/-- All local bounds are equivalent to a single inequality of measures
on the fibre. In particular, the class contains its own full-support
reference probability and all measures uniformly dominated by it. -/
theorem localClassBound_iff_le_probability
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) :
    S.LocalClassBound a μ ↔
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        μ t ≤ ENNReal.ofReal D • S.classProbability ρ s a t := by
  rw [← classBound_iff_local hcov, classBound_iff_eventually]
  obtain ⟨c, C, hc, hC, hm⟩ := classMajorant_mass hcov ha hz
  constructor
  · rintro ⟨B, hB, hb⟩
    refine ⟨B * C, mul_pos hB hC, ?_⟩
    filter_upwards [hb, hm] with t ht h
    have hp := (ENNReal.ofReal_pos.mpr hc).trans_le h.1
    have hf := h.2.trans_lt ENNReal.ofReal_lt_top
    apply (ht.le_smul_majorant hB).trans
    rw [classProbability, normalizedMeasure, smul_smul, ENNReal.ofReal_mul hB.le]
    refine smul_measure_mono ?_ le_rfl
    rw [mul_assoc]
    exact le_mul_of_one_le_right zero_le
      ((ENNReal.mul_inv_cancel hp.ne' hf.ne).symm.le.trans
        (mul_le_mul_of_nonneg_right h.2 zero_le))
  · rintro ⟨D, hD, hd⟩
    refine ⟨D * c⁻¹, by positivity, ?_⟩
    filter_upwards [hd, hm] with t ht h
    apply (classAt_iff_le_majorant (by positivity)).mpr
    apply ht.trans
    rw [classProbability, normalizedMeasure, smul_smul, ENNReal.ofReal_mul hD.le,
      ENNReal.ofReal_inv_of_pos hc]
    exact smul_measure_mono (mul_le_mul_of_nonneg_left (ENNReal.inv_le_inv.mpr h.1) zero_le)
      le_rfl

theorem classProbability_local (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ)
    (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) :
    S.LocalClassBound a (S.classProbability ρ s a) :=
  (localClassBound_iff_le_probability hcov ha hz).mpr
    ⟨1, zero_lt_one, .of_forall fun _ => by simp⟩

/-- Intrinsic existence and characterization. Choosing radii and an atlas
gives one reference probability. The equivalence shows that replacing
these by any other covering yields a uniformly comparable measure. -/
theorem exists_reference_probability (S : Family E X I d)
    (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) :
    ∃ ν : ∀ t : ℂ, Measure (S.fibre t),
      S.LocalClassBound a ν ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℂ), IsProbabilityMeasure (ν t) ∧ (ν t).IsOpenPosMeasure) ∧
      ∀ μ : ∀ t : ℂ, Measure (S.fibre t), S.LocalClassBound a μ ↔
        ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), μ t ≤ ENNReal.ofReal D • ν t := by
  obtain ⟨ρ, hρ, _⟩ := S.exists_adapted_radii zero_lt_one
  obtain ⟨s, _, _, hcov⟩ := hρ.exists_finite
  exact ⟨S.classProbability ρ s a, classProbability_local hcov ha hz,
    classProbability_full hcov ha hz, fun _ => localClassBound_iff_le_probability hcov ha hz⟩

end UniformSkoda.Snc.Family
