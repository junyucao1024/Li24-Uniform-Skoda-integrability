module

public import UniformSkoda.TestFunction.Lemma
public import UniformSkoda.TestFunction.Volume
public import UniformSkoda.TestFunction.GraphTrace
public import UniformSkoda.Snc.Regular

/-!
# The test function and the ambient volume in §2 of Li

The volume on each fibre is constructed from the same ambient
Hermitian metric as the trace. The estimates apply in particular to a
fixed Kähler metric. The proof of (3) by the logarithmic strip argument
also applies to any regular volume in one-branch charts.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace UniformSkoda.Snc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [MeasurableSpace X] [BorelSpace X]
    [Fintype I] {n d : ℕ}

/-- Li §2.1, Lemma 2.1. The metric determines the trace and the volume.
The support cutoff may be taken arbitrarily small, and one choice works
simultaneously for every adjacent component. -/
theorem lemma_2_1 {S : Family E X I (n + 1)} (hn : 0 < n)
    (G : S.AmbientMetric) (i : I) :
    ∃ h : X → ℝ, S.DivisorFunction i h ∧ Family.HasGoodTests G G.volume i h :=
  lemma_2_1_of_volume hn G G.positiveRegularVolume i

/-- Li §2.3, Proposition 2.4, equation (3) with the volume obtained from
the ambient Hermitian matrices. One set of radii works for all metrics. -/
theorem proposition_2_4_metric (S : Family E X I d) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Finset I → ℝ, S.AdaptedRadii ρ ∧ (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧
      ∀ G : S.AmbientMetric, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        G.IsVolumeAt t (G.volume t) ∧ (G.volume t).support = S.fibre t ∧
        ∀ u, S.Normalized t u → ∀ i,
          ((-C : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) ∧
          (∀ᵐ x ∂(G.volume t).restrict (S.fibre t ∩ S.region ρ {i}), ((u x).toReal : EReal) = u x) ∧
          IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (G.volume t) ∧
          -C ≤ (∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂G.volume t) := by
  obtain ⟨ρ, hr, he, _, h⟩ := proposition_2_4 S hε
  refine ⟨ρ, hr, he, fun G => ?_⟩
  obtain ⟨δ, _, C, hd, _, hc, hb⟩ :=
    h G.volume G.positiveHermitianVolume.hermitianVolume.regularVolume
  have hδ : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < δ :=
    eventually_nhdsWithin_of_eventually_nhds
      (continuousAt_id.norm.eventually_lt continuousAt_const (by simpa using hd))
  refine ⟨C, hc, ?_⟩
  filter_upwards [G.eventually_isVolumeAt, G.eventually_support_eq, self_mem_nhdsWithin, hδ]
    with t hv hs ht hlt
  refine ⟨hv, hs, fun u hu i => ?_⟩
  obtain ⟨hi, ha, hu', hl, _⟩ := (hb t (norm_pos_iff.mpr ht) hlt).2.2 u hu i
  exact ⟨hi, ha, hu', hl⟩

end UniformSkoda.Snc
