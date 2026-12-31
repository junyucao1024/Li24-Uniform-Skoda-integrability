module

public import UniformSkoda.Integration.Propagation

/-!
# Harnack estimates on the regular strata by integration by parts

These are Lemma 2.3 and Proposition 2.4 of Yang Li, Analysis & PDE 17 (2024), 2247–2256.
We follow the ball chain and signed integral argument of §2.3 for the
connected components of the divisor and a metric with local Kähler
potentials. The proof also covers relative dimension zero.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace UniformSkoda.Snc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    {n d : ℕ}

/-- Lemma 2.3. For any sufficiently thin adapted tubes, some regular
stratum satisfies both estimates. It can vary with the potential. -/
theorem lemma_2_3_by_chains (S : Family E X I d)
    (hc : ∀ i, IsPreconnected (S.component i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : Finset I → ℝ, S.AdaptedRadii ρ → (∀ J, ρ J ≤ ε) →
      ∀ μ : ℂ → Measure X, S.RegularVolume μ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u → ∃ i,
        ((-C : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) ∧
        IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (μ t) ∧
        -C ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂μ t := by
  obtain ⟨ε, hε, h⟩ := S.initial_sup
  refine ⟨ε, hε, ?_⟩
  intro ρ hρ hs μ hμ
  obtain ⟨A, hA, ha⟩ := h ρ fun J => ⟨hρ.1 J, hs J⟩
  obtain ⟨B, _, hb⟩ := hμ.ballChain_all hρ hc A
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [ha, hb] with t ht hchain
  intro u hu
  obtain ⟨i, hi⟩ := ht u hu
  obtain ⟨hInt, hle⟩ := hchain u hu i hi
  exact ⟨i, (EReal.coe_le_coe_iff.mpr (neg_le_neg (le_max_left _ _))).trans hi,
    hInt, (neg_le_neg (le_max_right _ _)).trans hle⟩

variable {S : Family E X I (n + 1)} {G : S.AmbientMetric}

/-- Equation (3) for every sufficiently thin adapted system. This is
the simultaneous version, including almost-everywhere finiteness and
integrability in the original Kähler volume. -/
theorem proposition_2_4_all_radii (hg : G.HasPotentials)
    (hc : ∀ i, IsPreconnected (S.component i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : Finset I → ℝ, S.AdaptedRadii ρ → (∀ J, ρ J ≤ ε) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        G.IsVolumeAt t (G.volume t) ∧ (G.volume t).support = S.fibre t ∧
        ∀ u, S.Normalized t u → (∀ᵐ x ∂G.volume t, ((u x).toReal : EReal) = u x) ∧
        ∀ i, ((-C : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) ∧
          IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (G.volume t) ∧
          -C ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂G.volume t := by
  obtain ⟨ε, hε, h⟩ := hg.all_sup hc
  refine ⟨ε, hε, ?_⟩
  intro ρ hρ hs
  obtain ⟨A, hA, ha⟩ := h ρ hρ hs
  obtain ⟨B, _, hb⟩ := G.positiveRegularVolume.regularVolume.ballChain_all hρ hc A
  obtain ⟨_, _, hp⟩ := hg.uniform_bound
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [ha, hb, hp, G.eventually_isVolumeAt, G.eventually_support_eq]
    with t ht hchain hfin hμ he
  refine ⟨hμ, he, ?_⟩
  intro u hu
  refine ⟨(hfin u hu).1, ?_⟩
  intro i
  have hi := ht u hu i
  obtain ⟨hInt, hle⟩ := hchain u hu i hi
  exact ⟨(EReal.coe_le_coe_iff.mpr (neg_le_neg (le_max_left _ _))).trans hi,
    hInt, (neg_le_neg (le_max_right _ _)).trans hle⟩

/-- Proposition 2.4 by the argument of §2.3. The tubes are constructed
with an arbitrary prescribed upper bound on their radii. -/
theorem proposition_2_4_by_parts (hg : G.HasPotentials)
    (hc : ∀ i, IsPreconnected (S.component i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Finset I → ℝ, S.AdaptedRadii ρ ∧ (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧
      (∀ J ∈ S.strata, (S.fibre 0 ∩ S.region ρ J).Nonempty) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        G.IsVolumeAt t (G.volume t) ∧ (G.volume t).support = S.fibre t ∧
        ∀ u, S.Normalized t u → (∀ᵐ x ∂G.volume t, ((u x).toReal : EReal) = u x) ∧
        ∀ i, ((-C : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) ∧
          IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (G.volume t) ∧
          -C ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂G.volume t := by
  obtain ⟨δ, hδ, h⟩ := proposition_2_4_all_radii hg hc
  obtain ⟨ρ, hr, hs, hm⟩ := S.exists_regular_radii (lt_min hε hδ)
  exact ⟨ρ, hr, fun J => ⟨hr.1 J, (hs J).trans (min_le_left _ _)⟩, hm,
    h ρ hr fun J => (hs J).trans (min_le_right _ _)⟩

end UniformSkoda.Snc
