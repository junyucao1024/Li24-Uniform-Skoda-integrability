module

public import UniformSkoda.Paper.Family
public import UniformSkoda.Theorem
import UniformSkoda.Descent.Algebraic
import UniformSkoda.WeightedRamifiedEstimate

/-!
# A formulation using only the original polynomial equations

Li, Theorem 1.3. The statement uses the graph characterization of the
measure in the parameter line times projective space. Thus it expresses
both existence and uniqueness directly on the given family. Projecting
to projective space removes the fixed first coordinate on each fibre.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory Metric KaehlerDifferential
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Paper

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k n : ℕ}
    {F : AlgebraicFamily s d k}

/-- Li (2) for a measure supported on the fibre at a specified parameter. -/
@[expose] def projectVolume (ν : Measure (ℂ × Point d)) : Measure (Point d) :=
  (normalizedMeasure ν).map Prod.snd

/-- Uniform Skoda integrability on the actual algebraic fibres. The two
equivalences characterize the base point and the unnormalized measure
uniquely. The constants precede both the fibre and the singular potential. -/
@[expose] def Estimate (A : CurveChart s) (m : ℕ) (η : F.Trivialization (n + 1)) : Prop :=
  ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
    ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧
    ∃ (q : ComplexPoint (Localization.Away s)) (ν : Measure (ℂ × Point d)),
      (∀ q', Above A t q' ↔ q' = q) ∧ (∀ ν', VolumeAt A η t q ν' ↔ ν' = ν) ∧
      0 < ν univ ∧ ν univ < ⊤ ∧ IsProbabilityMeasure (projectVolume ν) ∧
      projectVolume ν (F.fibre q)ᶜ = 0 ∧
      ∀ u : Point d → EReal, Normalized (F.fibre q) m t u →
        (∫⁻ x in F.fibre q, Skoda.exponentialWeight α (u x) ∂projectVolume ν) ≤ ENNReal.ofReal C

variable (A : CurveChart s) (η : F.Trivialization (n + 1))

theorem projectVolume_eq (t : ℂ) :
    projectVolume (((η.analyticForm A).volume t).map (embed A F)) = η.measure A t := by
  rw [projectVolume, ← normalizedMeasure_map (measurableEmbedding_embed A F).measurable.aemeasurable,
    Measure.map_map measurable_snd (measurableEmbedding_embed A F).measurable]
  rfl

/-- The graph tests determine the measure on the whole ambient space,
including its zero extension outside the family. -/
theorem volumeAt_iff {t : ℂ} (ht : t ∈ A.U) (hn : t ≠ 0)
    (h : ∀ μ, (η.analyticForm A).volume t = μ ↔ (η.analyticForm A).IsVolumeAt t μ)
    (ν : Measure (ℂ × Point d)) :
    VolumeAt A η t (A.away t) ν ↔ ν = ((η.analyticForm A).volume t).map (embed A F) := by
  have he := measurableEmbedding_embed A F
  constructor
  · intro hv
    have hnull : ν (range (embed A F))ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (fibre_subset A F ht hn)) hv.1
    have heq : (ν.comap (embed A F)).map (embed A F) = ν := by
      rw [he.map_comap]
      exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)
    rw [(h (ν.comap (embed A F))).mpr ((volumeAt_map_iff A η hn _).mp (heq.symm ▸ hv))]
    exact heq.symm
  · rintro rfl
    exact (volumeAt_map_iff A η hn _).mpr ((h _).mp rfl)

/-- The two proofs give the same statement on the original graph. -/
theorem estimate_of_analytic (m : ℕ) (hm : 0 < m)
    (hest : (η.analyticForm A).Estimate ((F.equations A).fsFamily m hm)) :
    Estimate A m η := by
  obtain ⟨δ, α, C, hδ, hα, hC, he⟩ := η.projective_of_estimate A m hm hest
  obtain ⟨ε, _, _, hε, _, _, hv⟩ := hest
  refine ⟨min δ ε, α, C, lt_min hδ hε, hα, hC, ?_⟩
  intro t ht hsm
  obtain ⟨htδ, htε⟩ := lt_min_iff.mp hsm
  obtain ⟨hU, hp, hsupp, hbound⟩ := he t ht htδ
  obtain ⟨hu, hpos, hfin, _⟩ := hv t ht htε
  have ht0 := norm_pos_iff.mp ht
  refine ⟨hU, A.away t, ((η.analyticForm A).volume t).map (embed A F),
    above_iff A hU ht0, volumeAt_iff A η hU ht0 hu, ?_⟩
  rw [(measurableEmbedding_embed A F).map_apply, preimage_univ, projectVolume_eq]
  exact ⟨hpos, hfin, hp, hsupp, hbound⟩

/-- Li, Theorem 1.3 in any regular coordinate of the base curve.
Apply the integration-by-parts Theorem 2.9 on the smooth reduced model. -/
theorem theorem_1_3 (A : CurveChart s) (F : AlgebraicFamily s d k) (m : ℕ) (hm : 0 < m)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (F.fibre q)) (η : F.Trivialization (n + 1)) :
    Estimate A m η :=
  estimate_of_analytic A η m hm (Descent.algebraic A F m hm hs hr hc η)

/-- Independent proof by propagation on the ramified charts, with the
same inputs, measure and quantifiers on potentials. -/
theorem theorem_1_3_direct (A : CurveChart s) (F : AlgebraicFamily s d k) (m : ℕ) (hm : 0 < m)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (F.fibre q)) (η : F.Trivialization (n + 1)) :
    Estimate A m η :=
  estimate_of_analytic A η m hm (UniformSkoda.estimate_via_classUpper A F m hm hs hr hc η)

/-- Starting with a marked point of a smooth affine complex curve, the
coordinate can be chosen before the family. No analytic or algebraic
assumption on a model occurs in the estimate. -/
theorem theorem_1_3_at [Algebra.Smooth ℂ R] (p : ComplexPoint R)
    (hp : Module.rankAtStalk Ω[R⁄ℂ] p.prime = 1) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
    ∀ {d k n : ℕ} (F : AlgebraicFamily s d k) (m : ℕ), 0 < m →
      (∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i)) →
      (∀ i (q : ComplexPoint (patchRing F.polynomial i)),
        Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n) →
      (∀ q, IsConnected (F.fibre q)) → ∀ η : F.Trivialization (n + 1), Estimate A m η := by
  obtain ⟨s, A, ha, hs⟩ := CurveChart.exists_of_smooth p hp
  exact ⟨s, A, ha, hs, fun F m => theorem_1_3 A F m⟩

end UniformSkoda.Paper
