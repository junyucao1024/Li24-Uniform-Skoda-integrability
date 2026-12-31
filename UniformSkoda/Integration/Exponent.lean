module

public import UniformSkoda.Snc.LocalClass
public import UniformSkoda.Integration.Scale

/-!
# One Skoda exponent for all the orders in Li (4)

The margin of the smaller chart is fixed geometrically. The local
exponential estimate at this margin precedes the weighted summation.
Taking the minimum over a finite family therefore fixes the exponent
before the orders, the tubular radii, the measure and the potential.
The size of the integral bound can depend on the orders.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family.AmbientMetric.HasPotentials

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} {S : Family E X I (n + 1)} {G : S.AmbientMetric}

/-- On one chart all systems of nonnegative real weights admit the
same exponent, including weights with different zero sets. -/
theorem exponent_on_piece (hg : G.HasPotentials) {P : S.Polydisc} (hp : P.Framed) :
    ∃ α : ℝ, 0 < α ∧ ∀ a : I → ℝ, (∀ i, 0 ≤ a i) →
      ∀ (ρ : Finset I → ℝ) (μ : ℂ → Measure X), P.StratumBound ρ a μ →
        ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
          ∀ β ≤ α, (∫⁻ x in S.fibre t ∩ P.piece ρ, Skoda.exponentialWeight β (u x) ∂μ t) ≤
            ENNReal.ofReal A := by
  obtain ⟨V, hV, hm⟩ := hp
  have hR : 0 < (1 : ℝ) / 2 := by norm_num
  have hR' : (1 : ℝ) / 2 < 1 := by norm_num
  have hbox := hg.corollary_2_8_at_margin (P.mem_atlas hV hm)
    (neg_pos.mpr (Real.log_neg hR hR')) hR'
  obtain ⟨α, hα, h⟩ := S.model.uniform_piece_exponent_of_scales (N := S.Normalized)
    (fun ht hu => hu.model ht) hR hR' hbox
  refine ⟨α, hα, ?_⟩
  rintro a ha ρ μ ⟨C, hC, hb⟩
  refine h (S.exponent a) (a ∘ P.label) (fun i => ha _) (P.class_zero_count_le a)
    (fun _ => P.piece ρ) μ ⟨C, hC, ?_⟩
  filter_upwards [hb] with t ht
  intro f hf
  refine (ht f hf).trans (mul_le_mul_right (lintegral_mono_set ?_) _)
  intro z hz
  exact ⟨hz.1, hz.2.1.le, ⟨_, mem_ball_zero_iff.mpr hz.2.1, rfl⟩, hz.2.2⟩

/-- Take the minimum of the exponents before exposing the weights
and sum the integral bounds afterwards. No disjointness is needed. -/
theorem exponent_on_pieces (hg : G.HasPotentials) (s : Finset S.Polydisc)
    (hs : ∀ P ∈ s, P.Framed) :
    ∃ α : ℝ, 0 < α ∧ ∀ a : I → ℝ, (∀ i, 0 ≤ a i) →
      ∀ (ρ : Finset I → ℝ) (μ : ℂ → Measure X), (∀ P ∈ s, P.StratumBound ρ a μ) →
        ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
          ∀ β ≤ α, (∫⁻ x in S.fibre t ∩ ⋃ P ∈ s, P.piece ρ,
            Skoda.exponentialWeight β (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, zero_lt_one, fun _ _ _ _ _ => ⟨1, zero_lt_one, .of_forall fun t u _ β _ => ?_⟩⟩
    simp
  | @insert P s _ ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨α, hα, hp⟩ := hg.exponent_on_piece hs.1
    obtain ⟨γ, hγ, h⟩ := ih hs.2
    refine ⟨min α γ, lt_min hα hγ, ?_⟩
    intro a ha ρ μ hμ
    rw [Finset.forall_mem_insert] at hμ
    obtain ⟨A, hA, h₁⟩ := hp a ha ρ μ hμ.1
    obtain ⟨B, hB, h₂⟩ := h a ha ρ μ hμ.2
    refine ⟨A + B, add_pos hA hB, ?_⟩
    filter_upwards [h₁, h₂] with t ht ht'
    intro u hu β hβ
    rw [Finset.set_biUnion_insert, inter_union_distrib_left, ENNReal.ofReal_add hA.le hB.le]
    exact (lintegral_union_le _ _ _).trans (add_le_add
      (ht u hu β (le_min_iff.mp hβ).1) (ht' u hu β (le_min_iff.mp hβ).2))

/-- Eliminate the auxiliary finite cover. The geometric data determine
the exponent alone. The measure is only required to satisfy the local
inequality separately in each adapted chart. -/
theorem exponent_local (hg : G.HasPotentials) :
    ∃ α : ℝ, 0 < α ∧ ∀ a : I → ℝ, (∀ i, 0 ≤ a i) →
      ∀ μ : ∀ t : ℂ, Measure (S.fibre t), S.LocalClassBound a μ →
        ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), μ t univ ≤ ENNReal.ofReal A ∧
          ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
            ∀ β ≤ α, (∫⁻ x, Skoda.exponentialWeight β (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  obtain ⟨ρ, hρ, _⟩ := S.exists_adapted_radii zero_lt_one
  obtain ⟨s, hs, _, hcov⟩ := hρ.exists_finite
  obtain ⟨α, hα, h⟩ := hg.exponent_on_pieces s hs
  refine ⟨α, hα, ?_⟩
  intro a ha μ hμ
  have hb := hμ.classBound ρ s
  obtain ⟨A, hA, h₁⟩ := h a ha ρ _ (classBound_iff.mp hb)
  obtain ⟨δ, B, hδ, _, h₂⟩ := hb.mass ha hcov
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [h₁, hcov, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0 : ℂ) hδ)] with t ht hc ht0 hδt
  refine ⟨(h₂ t (norm_pos_iff.mpr ht0) (mem_ball_zero_iff.mp hδt)).trans
    (ENNReal.ofReal_le_ofReal (le_max_right _ _)), ?_⟩
  intro u hu β hβ
  refine (fibre_estimate_iff (μ t) β _).mpr ?_ u hu
  intro v hv
  exact (lintegral_mono_set (subset_inter (Subset.refl _) hc)).trans
    ((ht v hv β hβ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

end UniformSkoda.Snc.Family.AmbientMetric.HasPotentials
