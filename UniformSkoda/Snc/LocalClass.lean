module

public import UniformSkoda.Snc.ClassAt
public import UniformSkoda.Snc.ClassCompare

/-!
# Independence of the cover in Li (4)

The quantitative stratum pieces give a finite way to check the local
condition. Equivalently one can test it on the smaller polydisc in
every adapted chart without mentioning tubular radii or a chosen atlas.
The proof allows the number of branches and the dependent coordinate
to change on an overlap.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X]
    {d : ℕ} (S : Family E X I d)

/-- The local upper bound of class `a` in every adapted chart. Both the
comparison constant and the punctured neighbourhood may depend on the
chart. No covering or stratification is specified. -/
@[expose] def LocalClassBound (a : I → ℝ) (μ : ∀ t : ℂ, Measure (S.fibre t)) : Prop :=
  ∀ P : S.Polydisc, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
    ((μ t).map Subtype.val).restrict P.small ≤
      ENNReal.ofReal (C / logLength t ^ S.exponent a) • P.chartMeasure a t

variable {S} [BorelSpace X] {ρ σ : Finset I → ℝ} {s s' : Finset S.Polydisc}
    {a : I → ℝ} {μ : ∀ t : ℂ, Measure (S.fibre t)} {t : ℂ} {C : ℝ}

theorem ClassAt.restrict_map {ν : Measure (S.fibre t)} (h : S.ClassAt ρ s a t C ν)
    {P : S.Polydisc} (hP : P ∈ s) :
    (ν.map Subtype.val).restrict (P.piece ρ) ≤
      ENNReal.ofReal (C / logLength t ^ S.exponent a) • P.classMeasure ρ a t := by
  have he := S.measurableEmbedding_fibre t
  have hm := Measure.map_mono (h P hP) he.measurable
  rw [he.restrict_map]
  rwa [Measure.map_smul _ he.measurable.aemeasurable, P.comparison_map] at hm

/-- A test on the whole small chart implies the test on any of its
stratum pieces with the same constant. -/
theorem Polydisc.restrict_piece (P : S.Polydisc) {ν : Measure X} {c : ℝ≥0∞}
    (h : ν.restrict P.small ≤ c • P.chartMeasure a t) (ρ : Finset I → ℝ) :
    ν.restrict (P.piece ρ) ≤ c • P.classMeasure ρ a t := by
  have h' := Measure.restrict_mono (show P.piece ρ ⊆ P.piece ρ from Subset.rfl) h
  rw [Measure.restrict_restrict (P.isOpen_piece ρ).measurableSet,
    inter_eq_self_of_subset_left (show P.piece ρ ⊆ P.small from inter_subset_left),
    Measure.restrict_smul, ← P.classMeasure_eq_restrict] at h'
  exact h'

/-- The all-chart test can be restricted to any finite system of
stratum pieces, whether it covers or not. -/
theorem LocalClassBound.classBound (h : S.LocalClassBound a μ)
    (ρ : Finset I → ℝ) (s : Finset S.Polydisc) : S.ClassBound ρ s a μ := by
  refine classBound_iff.mpr fun P _ => (P.stratumBound_iff_measure ρ a _).mpr ?_
  obtain ⟨C, hc, hm⟩ := h P
  refine ⟨C, hc, ?_⟩
  filter_upwards [hm] with t ht
  exact (Measure.restrict_mono_set _ inter_subset_right).trans (P.restrict_piece ht ρ)

private theorem cover_measure_le (ν : Measure (S.fibre t))
    (hcov : S.fibre t ⊆ ⋃ R ∈ s, R.piece ρ) (P : S.Polydisc) {A : Set X} (hA : MeasurableSet A) :
    (ν.map Subtype.val).restrict P.small A ≤
      ∑ R ∈ s, ((ν.map Subtype.val).restrict (R.piece ρ)).restrict P.small A := by
  have he := S.measurableEmbedding_fibre t
  simp_rw [Measure.restrict_apply hA, Measure.restrict_apply (hA.inter P.isOpen_small.measurableSet),
    he.map_apply]
  refine (measure_mono ?_).trans (measure_biUnion_finset_le s
    (fun R => Subtype.val ⁻¹' (A ∩ P.small ∩ R.piece ρ)))
  intro x hx
  obtain ⟨R, hR, hr⟩ := mem_iUnion₂.mp (hcov x.property)
  exact mem_iUnion₂.mpr ⟨R, hR, hx, hr⟩

/-- Quantitative change to one arbitrary chart. The loss is independent
of the radii, the fibre, the original comparison constant and the measure. -/
theorem Polydisc.exists_local_constant (P : S.Polydisc) (a : I → ℝ) (s : Finset S.Polydisc) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ρ : Finset I → ℝ) (t : ℂ), t ≠ 0 →
      S.fibre t ⊆ ⋃ R ∈ s, R.piece ρ → ∀ (C : ℝ) (ν : Measure (S.fibre t)),
        S.ClassAt ρ s a t C ν →
        (ν.map Subtype.val).restrict P.small ≤
          ENNReal.ofReal (K * C / logLength t ^ S.exponent a) • P.chartMeasure a t := by
  choose B hb h using fun R => P.classMeasure_restrict_le R a
  let K := 1 + ∑ R ∈ s, B R
  have hk : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun R _ => (hb R).le)
  refine ⟨K, hk, ?_⟩
  intro ρ t ht hcov C ν hν
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [smul_apply, smul_eq_mul, mul_div_assoc, ENNReal.ofReal_mul hk.le, mul_assoc]
  let L := ENNReal.ofReal (C / logLength t ^ S.exponent a)
  apply (cover_measure_le ν hcov P hA).trans
  calc
    _ ≤ ∑ R ∈ s, ENNReal.ofReal (B R) * (L * P.chartMeasure a t A) := by
      refine Finset.sum_le_sum fun R hR => ?_
      have h₁ := Measure.restrict_mono (show P.small ⊆ P.small from Subset.rfl)
        (hν.restrict_map hR)
      rw [Measure.restrict_smul] at h₁
      apply (h₁ A).trans
      rw [smul_apply, smul_eq_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h R t ht ρ A) zero_le
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun R _ => (hb R).le)]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_left zero_le_one)) zero_le

/-- A finite cover satisfying Li's condition supplies the required
uniform upper bound in *every* adapted chart. -/
theorem ClassBound.local (h : S.ClassBound ρ s a μ)
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ R ∈ s, R.piece ρ) :
    S.LocalClassBound a μ := by
  obtain ⟨C, hc, hh⟩ := classBound_iff_eventually.mp h
  intro P
  obtain ⟨K, hk, hK⟩ := P.exists_local_constant a s
  refine ⟨K * C, mul_pos hk hc, ?_⟩
  filter_upwards [hh, hcov, self_mem_nhdsWithin] with t ht hcov' ht0
  exact hK ρ t ht0 hcov' C _ ht

theorem classBound_iff_local
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ) :
    S.ClassBound ρ s a μ ↔ S.LocalClassBound a μ :=
  ⟨fun h => h.local hcov, fun h => h.classBound ρ s⟩

/-- The class depends neither on the tubular radii nor on the chosen
finite atlas, as long as the pieces cover the small nonzero fibres. -/
theorem classBound_iff_of_cover
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ)
    (hcov' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s', P.piece σ) :
    S.ClassBound ρ s a μ ↔ S.ClassBound σ s' a μ :=
  (classBound_iff_local hcov).trans (classBound_iff_local hcov').symm

end UniformSkoda.Snc.Family
