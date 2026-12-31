module

public import UniformSkoda.Integration.Torus

/-!
# Bounds on logarithmic boxes from integration by parts

Li §§2.4–2.5. Use integration by parts to obtain the central
box bound, then apply the two torus chords. Integrating the mean
deficit gives the L¹ estimate. For the exponential estimate, one
high point from the same mean suffices for the local Skoda theorem.
-/

public section
noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family.AmbientMetric.HasPotentials

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {G : S.AmbientMetric} {c : Chart X}

/-- Lemma 2.6 in logarithmic coordinates, before using Proposition 2.7. -/
theorem uniform_abs_boxes (hg : G.HasPotentials) (hc : c ∈ S.model.atlas) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ r, (∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) r i) →
        (∫⁻ z in logBox c.p c.q, (u (c.lift t (shift c.q r + z))).abs) ≤ ENNReal.ofReal A :=
  (hg.centreBound hc).abs_boxes hc

/-- Corollary 2.8 in logarithmic coordinates with the absolute-value
bound on the same box. The input to the fixed-domain Skoda argument
is the slice point obtained from the uniform mean deficit. -/
theorem uniform_boxes (hg : G.HasPotentials) (hc : c ∈ S.model.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ r, (∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) r i) →
        (∫⁻ z in logBox c.p c.q, (u (c.lift t (shift c.q r + z))).abs) ≤ ENNReal.ofReal A ∧
        (∫⁻ z in logBox c.p c.q, Skoda.exponentialWeight α
          (u (c.lift t (shift c.q r + z)))) ≤ ENNReal.ofReal A := by
  obtain ⟨H, hH, hs⟩ := (hg.centreBound hc).slice_point hc
  obtain ⟨P, hp, hP⟩ := c.exists_potential_bound
  obtain ⟨α, A, hα, hA, hbox⟩ := box_skoda c.p c.q hp hH
  refine ⟨α, A, hα, hA, ?_⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_logLength.eventually
    (eventually_ge_atTop 1), hs] with t ht hL hslice
  intro u hu
  exact hbox (c.length t) (logLength t) hL (u ∘ c.lift t)
    ((hu.model ht).tubePsh ht hc hP) (hslice u hu) (c.lift_angular t u)

end UniformSkoda.Snc.Family.AmbientMetric.HasPotentials
