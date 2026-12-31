module

public import UniformSkoda.Integration.Scale

/-!
# Li's scale averages via integration by parts

Li §§2.4–2.5, Lemma 2.6 and Corollary 2.8. We integrate in the independent
Cartesian coordinates, with the exact logarithmic volume of the open
annular product. Both results use the high points from the proof of
Proposition 2.4 by integration by parts. The absolute-value estimate is
proved independently of the exponential estimate.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {G : S.AmbientMetric} {ρ : ℝ}

/-- Li §2.5, Corollary 2.8. The exponent is chosen before the fibre,
potential and scale centre. The singular potential may have poles. -/
theorem corollary_2_8_by_parts (hg : G.HasPotentials) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 4)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ S.model.atlas) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ c ∈ s, ∀ u, S.Normalized t u → ∀ w ∈ c.coreDomain, c.map w ∈ S.fibre t →
        0 < logMeasure c.p c.q (dyadicScale w ρ) ∧ logMeasure c.p c.q (dyadicScale w ρ) < ⊤ ∧
          (∫⁻ z in dyadicScale w ρ, Skoda.exponentialWeight α (u (c.scalePoint t z))
              ∂logMeasure c.p c.q) ≤ ENNReal.ofReal C * logMeasure c.p c.q (dyadicScale w ρ) := by
  have hb : BoxBound S Skoda.exponentialWeight := by
    intro c hc
    obtain ⟨α, A, hα, hA, h⟩ := hg.full_boxes_of_lemma_2_6 hc
    exact ⟨α, A, hα, hA, h⟩
  obtain ⟨α, C, hα, hC, h⟩ := finite_dyadic hb (fun hβ hv =>
    EReal.exp_monotone (EReal.mul_le_mul_of_nonpos_right
      (EReal.coe_le_coe_iff.mpr (neg_le_neg hβ)) hv)) hρ hρ' s hs
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨δ, α, C, hδ, hα, hC, ?_⟩
  intro t ht ht' c hc u hu
  exact hd (y := t) (by rwa [dist_zero_right]) (norm_pos_iff.mp ht) c hc u hu α le_rfl C le_rfl

/-- The two estimates with one constant and one punctured disc. -/
theorem uniform_dyadic_average_by_parts (hg : G.HasPotentials) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 4)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ S.model.atlas) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ c ∈ s, ∀ u, S.Normalized t u → ∀ w ∈ c.coreDomain, c.map w ∈ S.fibre t →
        c.AverageBound t u α C (dyadicScale w ρ) := by
  obtain ⟨δ, A, hδ, hA, ha⟩ := lemma_2_6_by_parts hg hρ hρ' s hs
  obtain ⟨ε, α, B, hε, hα, -, hb⟩ := corollary_2_8_by_parts hg hρ hρ' s hs
  refine ⟨min δ ε, α, max A B, lt_min hδ hε, hα, hA.trans_le (le_max_left _ _), ?_⟩
  intro t ht ht' c hc u hu w hw hwt
  obtain ⟨hV, hf, h⟩ := ha t ht (lt_min_iff.mp ht').1 c hc u hu w hw hwt
  have h' := (hb t ht (lt_min_iff.mp ht').2 c hc u hu w hw hwt).2.2
  exact ⟨hV, hf, h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _),
    h'.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)⟩

end UniformSkoda.Snc
