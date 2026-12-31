module

public import UniformSkoda.Forms.Inverse
public import UniformSkoda.Forms.GraphCover
public import UniformSkoda.WeightedGraphCompatible
public import UniformSkoda.Forms.Uniform

/-!
# Construction and integrability of the measure in Li (2)

All charts testing the equation for the relative form are compatible
and cover the compact fibres near the puncture. This gives a unique
measure on each such fibre. We define its normalization on the original
space and prove the uniform estimate for that very measure.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal

namespace UniformSkoda

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {n d : ℕ}
  [MeasurableSpace S]

namespace CanonicalForm

variable (Ω : CanonicalForm M S t d)

/-- The unnormalized volume specified by the graph formula for the
relative form. Extend by zero where this does not specify a unique measure. -/
@[expose] def volume (s : ℂ) : Measure S := by
  classical
  exact if h : ∃! μ : Measure S, Ω.IsVolumeAt s μ then h.exists.choose else 0

/-- Li (2), with the positive dimension factor cancelled. -/
@[expose] def probability (s : ℂ) : Measure S := normalizedMeasure (Ω.volume s)

theorem isVolumeAt_volume {s : ℂ} (h : ∃! μ : Measure S, Ω.IsVolumeAt s μ) :
    Ω.IsVolumeAt s (Ω.volume s) := by
  rw [volume, dite_eq_left h]
  exact h.exists.choose_spec

theorem volume_eq_iff {s : ℂ} (h : ∃! μ : Measure S, Ω.IsVolumeAt s μ) (μ : Measure S) :
    Ω.volume s = μ ↔ Ω.IsVolumeAt s μ :=
  ⟨fun he => he ▸ Ω.isVolumeAt_volume h, fun hμ => h.unique (Ω.isVolumeAt_volume h) hμ⟩

/-- Existence and uniqueness in (2), support, and the full uniform estimate
in the same range of parameters, with the measure determined by the form. -/
@[expose] def Estimate (A : FSFamily S) : Prop :=
  ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
    (∀ μ : Measure S, Ω.volume s = μ ↔ Ω.IsVolumeAt s μ) ∧
    0 < Ω.volume s univ ∧ Ω.volume s univ < ⊤ ∧
    IsProbabilityMeasure (Ω.probability s) ∧ Ω.probability s (A.fibre s)ᶜ = 0 ∧
    ∀ u : S → EReal, A.Normalized s u →
      (∫⁻ y in A.fibre s, Skoda.exponentialWeight α (u y) ∂Ω.probability s) ≤ ENNReal.ofReal C

/-- Forget the construction and normalization clauses. -/
theorem Estimate.uniformSkoda {Ω : CanonicalForm M S t d} {A : FSFamily S}
    (h : Ω.Estimate A) : A.HasSkodaEstimate Ω.probability := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := h
  exact ⟨δ, α, C, hδ, hα, hC, fun s hs hs' => (h s hs hs').2.2.2.2.2⟩

end CanonicalForm

namespace Reduction.Modification

variable {B : Modification M S t (n + 1)} [BorelSpace S]

/-- Existence and uniqueness for every sufficiently small nonzero fibre
are consequences of compactness and the graph coordinate changes. -/
theorem Uniformization.volume_unique (L : B.Uniformization)
    (Ω : CanonicalForm M S t (n + 1)) (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : S => t y) ⁻¹' closedBall 0 ρ)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃! μ : Measure S, Ω.IsVolumeAt s μ := by
  obtain ⟨ρ, hρ, hk⟩ := hp
  filter_upwards [L.graph_cover ht, mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds (0 : ℂ) hρ)] with s hs hρs
  have hc : IsClosed ((fun y : S => t y) ⁻¹' {s}) :=
    isClosed_singleton.preimage (ht.continuous.comp continuous_subtypeVal)
  have hK := hk.of_isClosed_subset hc (preimage_mono (singleton_subset_iff.mpr hρs))
  exact Ω.exists_volumeAt ht hK (Ω.graph_atlas (B.graph_inverse ht.continuous) hs)

/-- Integrability and probability on the original fibres, including
existence of the unnormalized volume and its uniqueness among all measures. -/
theorem estimate (B : Modification M S t (n + 1)) (A : FSFamily S)
    (Ω : CanonicalForm M S t (n + 1)) (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t)
    (hA : A.π = fun y : S => t y)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : S => t y) ⁻¹' closedBall 0 ρ))
    (hconn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsConnected (A.fibre s))
    (hframe : FSFamily.HasFrames M A) : Ω.Estimate A := by
  have hc := hconn.mono fun _ hs => hs.isPreconnected
  simp only [FSFamily.fibre, hA] at hc
  obtain ⟨L, hf, h⟩ := B.exists_framed A Ω ht.continuous hp hc hframe
  have hu := L.volume_unique Ω ht hp
  have hv : Ω.IsVolume Ω.volume := hu.mono fun _ => Ω.isVolumeAt_volume
  obtain ⟨⟨δ, α, C, hδ, hα, hC, hbound⟩, hm⟩ :=
    Uniformization.transfer ht.continuous hA (hconn.mono fun _ hs => hs.nonempty) hf h hv
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhdsWithin_iff.mp (hu.and hm)
  refine ⟨min δ ε, α, C, lt_min hδ hε, hα, hC, ?_⟩
  intro s hs hsmall
  obtain ⟨hsδ, hsε⟩ := lt_min_iff.mp hsmall
  obtain ⟨huniq, hn, hfin, hprob, hsupp⟩ :=
    he (show s ∈ ball 0 ε ∩ ({0}ᶜ : Set ℂ) from ⟨mem_ball_zero_iff.mpr hsε, norm_pos_iff.mp hs⟩)
  exact ⟨Ω.volume_eq_iff huniq, hn, hfin, hprob, hsupp, hbound s hs hsδ⟩

end Reduction.Modification
end UniformSkoda
