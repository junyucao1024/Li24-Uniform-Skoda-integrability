module

public import UniformSkoda.Transport
public import UniformSkoda.WeightedNormalize
import UniformSkoda.WeightedGraphVolume

/-!
# Normalization on the original fibres

Li, §§3.1–3.2. A single image patch supplies positive mass. Finitely many
image patches cover the original fibre and give a finite upper bound.
After descending through the finite base map this justifies the
normalization in (2). Each chart can have its own range of parameters.
-/

public section

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.FSFamily

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y]

/-- Positive finite area on individual image patches, as obtained from
`Model.graph_core_mass`, implies positive finite total area downstairs. -/
theorem mass_of_core_mass (A : FSFamily Y) (M : Model X) (F : X → Y)
    (vol : ℂ → Measure Y) {N : ℕ} (hN : 0 < N) (hne : M.atlas.Nonempty)
    (hsupp : ∀ᶠ t in 𝓝[≠] (0 : ℂ), vol t (A.fibre t)ᶜ = 0)
    (hF : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), SurjOn F (M.fibre τ) (A.fibre (τ ^ N)))
    (hmass : ∀ c ∈ M.atlas, ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      0 < vol (τ ^ N) (F '' (M.fibre τ ∩ c.core)) ∧
        vol (τ ^ N) (F '' (M.fibre τ ∩ c.core)) < ∞) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), 0 < vol t univ ∧ vol t univ < ∞ := by
  obtain ⟨s, hs, hcov⟩ := M.finite_cover
  obtain ⟨c, hc⟩ := hne
  have hs' : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ d ∈ s,
      vol (τ ^ N) (F '' (M.fibre τ ∩ d.core)) < ∞ :=
    (eventually_all_finset s).mpr fun d hd => (hmass d (hs d hd)).mono fun _ h => h.2
  have hup : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), 0 < vol (τ ^ N) univ ∧
      vol (τ ^ N) (A.fibre (τ ^ N)) < ∞ := by
    filter_upwards [hmass c hc, hs', hcov, hF] with τ hp hfin hcover hsurj
    refine ⟨hp.1.trans_le (measure_mono (subset_univ _)), ?_⟩
    have hsub : A.fibre (τ ^ N) ⊆ ⋃ d ∈ s, F '' (M.fibre τ ∩ d.core) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hsurj hy
      obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp (hcover hx)
      exact mem_iUnion₂.mpr ⟨d, hd, x, ⟨hx, hxd⟩, rfl⟩
    exact (measure_mono hsub).trans_lt
      ((measure_biUnion_finset_le s _).trans_lt (ENNReal.sum_lt_top.mpr hfin))
  obtain ⟨δ, hδ, hroot⟩ := small_pow_roots hN hup
  filter_upwards [hsupp, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hδ),
    self_mem_nhdsWithin] with t hnull ht ht0
  obtain ⟨τ, rfl, hpos, hfin⟩ := hroot t (norm_pos_iff.mpr ht0) (mem_ball_zero_iff.mp ht)
  refine ⟨hpos, lt_of_le_of_lt ?_ hfin⟩
  simpa [hnull] using measure_union_le (μ := vol (τ ^ N))
    (A.fibre (τ ^ N)) (A.fibre (τ ^ N))ᶜ

/-- The normalized volume is a probability measure supported on the
corresponding fibre of the original family. -/
theorem probability_of_core_mass (A : FSFamily Y) (M : Model X) (F : X → Y)
    (vol : ℂ → Measure Y) {N : ℕ} (hN : 0 < N) (hne : M.atlas.Nonempty)
    (hsupp : ∀ᶠ t in 𝓝[≠] (0 : ℂ), vol t (A.fibre t)ᶜ = 0)
    (hF : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), SurjOn F (M.fibre τ) (A.fibre (τ ^ N)))
    (hmass : ∀ c ∈ M.atlas, ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      0 < vol (τ ^ N) (F '' (M.fibre τ ∩ c.core)) ∧
        vol (τ ^ N) (F '' (M.fibre τ ∩ c.core)) < ∞) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsProbabilityMeasure (normalizedMeasure (vol t)) ∧
      normalizedMeasure (vol t) (A.fibre t)ᶜ = 0 := by
  filter_upwards [A.mass_of_core_mass M F vol hN hne hsupp hF hmass, hsupp] with t ht hn
  exact ⟨normalizedMeasure_probability ht.1 ht.2, normalizedMeasure_null hn⟩

omit [MeasurableSpace Y] in
/-- Nonemptiness of the atlas follows from nonemptiness of the original
nearby fibres and surjectivity after base change. -/
theorem atlas_nonempty_of_surjOn (A : FSFamily Y) (M : Model X) (F : X → Y)
    {N : ℕ} (hN : 0 < N) (hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (A.fibre t).Nonempty)
    (hF : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), SurjOn F (M.fibre τ) (A.fibre (τ ^ N))) :
    M.atlas.Nonempty := by
  obtain ⟨s, hs, hcov⟩ := M.finite_cover
  have ht := tendsto_pow_punctured hN
  obtain ⟨τ, hcover, hsurj, y, hy⟩ := (hcov.and (hF.and (ht.eventually hne))).exists
  obtain ⟨x, hx, _⟩ := hsurj hy
  obtain ⟨c, hc, _⟩ := mem_iUnion₂.mp (hcover hx)
  exact ⟨c, hs c hc⟩

end UniformSkoda.FSFamily
