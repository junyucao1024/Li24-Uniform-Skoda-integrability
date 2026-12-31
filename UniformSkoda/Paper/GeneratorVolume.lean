module

public import UniformSkoda.Paper.GeneratorRatio

/-!
# Independence of the normalized relative measure

Li §1, (2). If two generators differ by a scalar on one fibre, its
squared modulus is the ratio of the raw volumes. It cancels exactly
upon normalization. The neighbourhood of the marked point on which
the conclusion holds is chosen before either generator.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal

namespace UniformSkoda

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {n d : ℕ} {s : ℂ}
    [MeasurableSpace S]

/-- Multiplication by a fibrewise scalar changes the raw measure by
the squared modulus. The hypothesis is needed only at parameter `s`. -/
theorem CanonicalForm.IsVolumeAt.smul_of_coefficient_eq {Ω Ψ : CanonicalForm M S t d}
    {ν : Measure S} (hν : Ψ.IsVolumeAt s ν) {a : ℂ}
    (ha : ∀ {p q : ℕ} (h : p + q + 1 = d) {f : Ambient p q → S}
      {w : Ambient p q}, ParametrizesAt M f w → t (f w) = s →
        Ω.coefficient h f w = a * Ψ.coefficient h f w) :
    Ω.IsVolumeAt s (ENNReal.ofReal (‖a‖ ^ 2) • ν) := by
  refine ⟨by rw [smul_apply, hν.1, smul_zero], ?_⟩
  intro p q h f V hV hi hf U hU σ hσ hm hp hs hn H hH
  rw [setLIntegral_smul_measure, smul_eq_mul, hν.2 h f V hV hi hf U hU σ hσ hm hp hs hn H hH,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun hU.measurableSet
  intro z hz
  dsimp only
  rw [ha h (hf _ (hm hz)).1 (hs z hz), mul_div_assoc, norm_mul, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]

namespace Reduction.Modification

variable [BorelSpace S] {B : Modification M S t (n + 1)}

/-- A common punctured neighbourhood and an unnormalized comparison
for all choices of the two generating sections, in either order. -/
theorem Uniformization.eventually_volume_smul (L : B.Uniformization)
    (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : S => t y) ⁻¹' closedBall 0 ρ))
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsConnected ((fun y : S => t y) ⁻¹' {s})) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ Ω Ψ : CanonicalForm M S t (n + 1),
      (∀ ν, Ω.IsVolumeAt s ν ↔ ν = Ω.volume s) ∧
      (∃ a : ℂ, a ≠ 0 ∧ Ω.volume s = ENNReal.ofReal (‖a‖ ^ 2) • Ψ.volume s) ∧
      Ω.probability s = Ψ.probability s := by
  obtain ⟨ρ, hρ, hK⟩ := hp
  filter_upwards [L.graph_cover ht, hc, mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds (0 : ℂ) hρ)] with s hcov hconn hs
  have hclosed : IsClosed ((fun y : S => t y) ⁻¹' {s}) :=
    isClosed_singleton.preimage (ht.continuous.comp continuous_subtypeVal)
  have hk := hK.of_isClosed_subset hclosed (preimage_mono (singleton_subset_iff.mpr hs))
  have hu (Ω : CanonicalForm M S t (n + 1)) : ∃! ν : Measure S, Ω.IsVolumeAt s ν :=
    Ω.exists_volumeAt ht hk (Ω.graph_atlas (B.graph_inverse ht.continuous) hcov)
  intro Ω Ψ
  obtain ⟨a, ha, heq⟩ := B.exists_coefficient_scalar ht.continuous hcov hk hconn Ω Ψ
  have hvol := (Ω.volume_eq_iff (hu Ω) _).mpr
    ((Ψ.isVolumeAt_volume (hu Ψ)).smul_of_coefficient_eq heq)
  refine ⟨fun ν => (Ω.volume_eq_iff (hu Ω) ν).symm.trans eq_comm, ⟨a, ha, hvol⟩, ?_⟩
  rw [CanonicalForm.probability, hvol, normalizedMeasure_norm_sq_smul _ ha]
  rfl

end Reduction.Modification
end UniformSkoda
