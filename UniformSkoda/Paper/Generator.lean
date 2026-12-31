module

public import UniformSkoda.Paper.Estimate
public import UniformSkoda.Paper.GeneratorVolume
import UniformSkoda.Reduction.RamifiedFamily

/-!
# A uniform estimate independent of the trivialization

Li, (2) and Theorem 1.3. Start with the homogeneous equations over the
punctured curve and the existence of a trivializing section. The choice
of such a section may be made after the parameter. Every choice gives
the same probability measure on the given projective fibre.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory Metric KaehlerDifferential
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Paper

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k n : ℕ}
    (A : CurveChart s) (F : AlgebraicFamily s d k)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (F.fibre q))

include hs hr hc

/-- On a common punctured neighbourhood all generators give proportional
raw measures in the original projective graph tests. -/
theorem eventually_generator_comparison :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ η ξ : F.Trivialization (n + 1),
      (∀ ν, VolumeAt A η t (A.away t) ν ↔
        ν = ((η.analyticForm A).volume t).map (embed A F)) ∧
      (∃ a : ℂ, a ≠ 0 ∧ ((η.analyticForm A).volume t).map (embed A F) =
        ENNReal.ofReal (‖a‖ ^ 2) • (((ξ.analyticForm A).volume t).map (embed A F))) ∧
      η.measure A t = ξ.measure A t := by
  obtain ⟨B, L, -⟩ := F.exists_ramified_model A hs hr hc
  have he := L.eventually_volume_smul (contMDiff_parameter A.U d)
    ((F.equations A).fsFamily_proper 1 Nat.one_pos A.zero)
    (F.eventually_isConnected_fibre A 1 Nat.one_pos hc)
  filter_upwards [he, mem_nhdsWithin_of_mem_nhds (A.U.isOpen.mem_nhds A.zero),
    self_mem_nhdsWithin] with t h ht hn η ξ
  obtain ⟨hu, ⟨a, ha, hv⟩, hp⟩ := h (η.analyticForm A) (ξ.analyticForm A)
  have huniq (ν) : (η.analyticForm A).volume t = ν ↔ (η.analyticForm A).IsVolumeAt t ν :=
    eq_comm.trans (hu ν).symm
  refine ⟨volumeAt_iff A η ht hn huniq, ⟨a, ha, ?_⟩, ?_⟩
  · rw [hv, Measure.map_smul _ (measurableEmbedding_embed A F).measurable.aemeasurable]
  · rw [AlgebraicFamily.Trivialization.measure, hp]
    rfl

/-- Independence of the probability measure in (2) for all sufficiently
small nonzero parameters. -/
theorem eventually_measure_eq :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ η ξ : F.Trivialization (n + 1),
      η.measure A t = ξ.measure A t :=
  (eventually_generator_comparison A F hs hr hc).mono fun _ h η ξ => (h η ξ).2.2

omit hs hr hc in
/-- The ratio is nonzero, hence the raw measures have the same
normalization and are simultaneously finite and nonzero. -/
private theorem positive_finite_of_multiple {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} (hpos : 0 < ν univ) (hfin : ν univ < ⊤) {a : ℂ} (ha : a ≠ 0) :
    0 < (ENNReal.ofReal (‖a‖ ^ 2) • ν) univ ∧
    (ENNReal.ofReal (‖a‖ ^ 2) • ν) univ < ⊤ := by
  rw [smul_apply, smul_eq_mul]
  exact ⟨ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr ha) _), hpos⟩,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin⟩

/-- The same probability measure and constants work for all generators. -/
@[expose] def GeneratorEstimate (n m : ℕ) : Prop :=
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
      ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧
      ∃ (q : ComplexPoint (Localization.Away s)) (μ : Measure (Point d)),
        (∀ q', Above A t q' ↔ q' = q) ∧ IsProbabilityMeasure μ ∧ μ (F.fibre q)ᶜ = 0 ∧
        (∀ η : F.Trivialization (n + 1), ∃ ν : Measure (ℂ × Point d),
          (∀ ν', VolumeAt A η t q ν' ↔ ν' = ν) ∧
          0 < ν univ ∧ ν univ < ⊤ ∧ projectVolume ν = μ) ∧
        ∀ u : Point d → EReal, Normalized (F.fibre q) m t u →
          (∫⁻ x in F.fibre q, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C

/-- The graph estimate for one generating form suffices. The proof of
independence only uses proportionality of forms on the connected fibres. -/
theorem all_generators {m : ℕ} {ξ : F.Trivialization (n + 1)} (hest : Estimate A m ξ) :
    GeneratorEstimate A F n m := by
  obtain ⟨ε, α, C, hε, hα, hC, hbound⟩ := hest
  obtain ⟨ρ, hρ, hgen⟩ :=
    Metric.mem_nhdsWithin_iff.mp (eventually_generator_comparison A F hs hr hc)
  refine ⟨min ε ρ, α, C, lt_min hε hρ, hα, hC, ?_⟩
  intro t ht hsm
  obtain ⟨htε, htρ⟩ := lt_min_iff.mp hsm
  have ht0 := norm_pos_iff.mp ht
  obtain ⟨hU, q, ν, hq, hν, hpos, hfin, hp, hsupp, hest⟩ := hbound t ht htε
  have hqt : A.away t = q := (hq _).mp ((above_iff A hU ht0 _).mpr rfl)
  subst q
  have h := hgen (show t ∈ ball 0 ρ ∩ ({0}ᶜ : Set ℂ) from ⟨mem_ball_zero_iff.mpr htρ, ht0⟩)
  have hνξ := ((h ξ ξ).1 ν).mp ((hν ν).mpr rfl)
  subst ν
  refine ⟨hU, A.away t, _, hq, hp, hsupp, ?_, hest⟩
  intro η
  obtain ⟨hu, ⟨a, ha, hv⟩, hη⟩ := h η ξ
  refine ⟨_, hu, ?_, ?_, ?_⟩
  · rw [hv]
    exact (positive_finite_of_multiple hpos hfin ha).1
  · rw [hv]
    exact (positive_finite_of_multiple hpos hfin ha).2
  · rwa [projectVolume_eq, projectVolume_eq]

/-- Theorem 1.3 with just existence of a trivialization. The probability
measure is the common normalization of the graph measures of every
trivializing section, with a single choice of the constants. -/
theorem theorem_1_3_uniform_generator (m : ℕ) (hm : 0 < m)
    (he : Nonempty (F.Trivialization (n + 1))) :
    GeneratorEstimate A F n m := by
  obtain ⟨ξ⟩ := he
  exact all_generators A F hs hr hc (theorem_1_3 A F m hm hs hr hc ξ)

end UniformSkoda.Paper
