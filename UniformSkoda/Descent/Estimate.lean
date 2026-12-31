module

public import UniformSkoda.Descent.Transfer
public import UniformSkoda.Descent.Density
public import UniformSkoda.Descent.Graph

/-!
# Theorem 1.3 from a smooth modification and the integration-by-parts estimate

The only data used from the geometry are the maps, the metric and
its comparison on discs. The measure and its growth, the class bounds
and all constants are constructed here or in the lemmas above.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Descent

open MeasureTheory Metric Reduction
open scoped Topology ENNReal Manifold ContDiff

universe u v

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n N : ℕ} {S : Snc.Family E X I (n + 1)}
    {G : Type v} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {M : AnalyticManifold.{u} ℂ G} {U : Set M} {t : M → ℂ}
    {F : X → U} {Ω : CanonicalForm M U t (n + 1)}

namespace Cover

variable (h : Cover S M t N F)
include h

variable [Fintype I] [MeasurableSpace U] [BorelSpace U]

theorem estimate (B : Modification M U t (n + 1)) (A : FSFamily U)
    (Ω : CanonicalForm M U t (n + 1)) (ht : ContMDiff 𝓘(ℂ,G) 𝓘(ℂ) ω t)
    (hA : A.π = fun y : U => t y)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : U => t y) ⁻¹' closedBall 0 ρ))
    (hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (A.fibre s).Nonempty)
    (hk : S.KahlerPotentials)
    (hpull : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ u, A.Normalized (τ ^ N) u → S.Normalized τ (u ∘ F)) :
    Ω.Estimate A := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have he (s : ℂ) : A.fibre s = (fun y : U => t y) ⁻¹' {s} := by rw [FSFamily.fibre,hA]
  have hu := h.unique B Ω ht hp
  have hv : Ω.IsVolume Ω.volume := hu.mono fun _ => Ω.isVolumeAt_volume
  simp only [he] at hne
  obtain ⟨l,c,_,_,hg,_,ho,_,hc⟩ := h.image_estimates hv hne
  have hi : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), BijOn F ((h.model Ω).fibre τ) (A.fibre (τ ^ N)) := by
    simp only [he]
    exact h.bij
  obtain ⟨δ,α,C,hδ,hα,hC,hbound⟩ :=
    transfer hk rfl (h.subset Ω) ho h.pos hc h.continuous hi hpull
  obtain ⟨ε,hε,hnear⟩ := Metric.mem_nhdsWithin_iff.mp (hu.and (hv.and hg.positive_finite))
  refine ⟨min δ ε,α,C,lt_min hδ hε,hα,hC,?_⟩
  intro s hs hsmall
  obtain ⟨hsδ,hsε⟩ := lt_min_iff.mp hsmall
  obtain ⟨huniq,hvol,hp,hfin⟩ :=
    hnear (show s ∈ ball 0 ε ∩ ({0}ᶜ : Set ℂ) from ⟨mem_ball_zero_iff.mpr hsε,norm_pos_iff.mp hs⟩)
  refine ⟨Ω.volume_eq_iff huniq,hp,hfin,normalizedMeasure_probability hp hfin,?_,
    hbound s hs hsδ⟩
  rw [he]
  exact normalizedMeasure_null hvol.1

end Cover

end UniformSkoda.Descent
