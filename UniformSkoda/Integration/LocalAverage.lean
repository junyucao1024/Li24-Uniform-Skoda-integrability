module

public import UniformSkoda.Integration.AverageLog
public import UniformSkoda.ScaleAverage

/-!
# Li's Lemma 2.6 on the full annular products

The L¹ estimate uses the central box and the convex torus average.
The geometric conversion to the actual logarithmic measure also
applies to the exponential weight in Corollary 2.8.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {G : S.AmbientMetric} {ρ : ℝ}

@[expose] def BoxBound (S : Family E X I (n + 1)) (W : ℝ → EReal → ℝ≥0∞) : Prop :=
  ∀ c ∈ S.model.atlas, ∃ α A : ℝ, 0 < α ∧ 0 < A ∧
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ r, (∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) r i) →
        (∫⁻ z in logBox c.p c.q, W α (u (c.lift t (shift c.q r + z)))) ≤ ENNReal.ofReal A

@[expose] def DyadicBound (W : ℝ → EReal → ℝ≥0∞) (c : Chart X) (ρ : ℝ)
    (t : ℂ) (u : X → EReal) (β D : ℝ) (w : Ambient c.p c.q) : Prop :=
  0 < logMeasure c.p c.q (dyadicScale w ρ) ∧ logMeasure c.p c.q (dyadicScale w ρ) < ⊤ ∧
    (∫⁻ z in dyadicScale w ρ, W β (u (c.scalePoint t z)) ∂logMeasure c.p c.q) ≤
      ENNReal.ofReal D * logMeasure c.p c.q (dyadicScale w ρ)

/-- The polar formula removes the centre from the logarithmic mass.
A weight monotone in its exponent on nonpositive values allows one
common exponent to be chosen across a finite family of charts. -/
private theorem chart_dyadic {W : ℝ → EReal → ℝ≥0∞} (hbox : BoxBound S W)
    (hmono : ∀ {β α : ℝ} {v : EReal}, β ≤ α → v ≤ 0 → W β v ≤ W α v)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 4) {c : Chart X} (hc : c ∈ S.model.atlas) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ β ≤ α, ∀ D ≥ C, ∀ w ∈ c.coreDomain, c.map w ∈ S.fibre t →
        DyadicBound W c ρ t u β D w := by
  have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hpos : (0 : ℝ) < 2 := by norm_num
  let V := volume (annularLogBox c.p c.q 2 ρ)
  have hsub := annularLogBox_subset_logBox c.p c.q h₂ hpos hρ'
  have hV : 0 < V := annularLogBox_volume_pos c.p c.q (by norm_num) hρ
  have hf : V < ⊤ := (measure_mono hsub).trans_lt (logBox_volume_lt_top c.p c.q)
  have hv := ENNReal.toReal_pos hV.ne' hf.ne
  obtain ⟨α, A, hα, hA, h⟩ := hbox c hc
  refine ⟨α, A / V.toReal, hα, div_pos hA hv, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h] with t ht ht'
  intro u hu β hβ D hD w hw hwt
  have hbound : ENNReal.ofReal A ≤ ENNReal.ofReal D * V := by
    have hd := (div_pos hA hv).trans_le hD
    rw [← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_mul hd.le]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hv).mp hD)
  obtain ⟨ζ, he, hθ⟩ := S.model.exists_lift hc ht (c.coreDomain_subset hw) hwt
  have hz := c.mem_of_logParam_mem_coreDomain ht (he.symm ▸ hw) hθ
  have hr : ∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) (radial ζ) i := by
    intro i
    linarith [hz.1 i]
  rw [DyadicBound, ← he, dyadicScale_logParam, logMeasure_annularScale _ _ hpos]
  refine ⟨hV, hf, ?_⟩
  rw [lintegral_annularScale _ hpos]
  simp only [Chart.scalePoint_polarProjection]
  apply (lintegral_mono_set hsub).trans
  apply le_trans _ ((ht' u hu _ hr).trans hbound)
  refine setLIntegral_mono' (isCompact_logBox _ _).measurableSet fun z hz' => ?_
  exact hmono hβ ((hu.model ht).nonpos (S.model.lift_mem_fibre hc ht (shift_logBox_mem_tube hr hz')))

theorem finite_dyadic {W : ℝ → EReal → ℝ≥0∞} (hbox : BoxBound S W)
    (hmono : ∀ {β α : ℝ} {v : EReal}, β ≤ α → v ≤ 0 → W β v ≤ W α v)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 4)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ S.model.atlas) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ c ∈ s, ∀ u, S.Normalized t u →
      ∀ β ≤ α, ∀ D ≥ C, ∀ w ∈ c.coreDomain, c.map w ∈ S.fibre t →
        DyadicBound W c ρ t u β D w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 1, zero_lt_one, zero_lt_one, .of_forall fun _ _ h => by simp at h⟩
  | @insert c s _ ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨α, A, hα, hA, h⟩ := chart_dyadic hbox hmono hρ hρ' hs.1
    obtain ⟨γ, B, hγ, hB, h'⟩ := ih hs.2
    refine ⟨min α γ, max A B, lt_min hα hγ, hA.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [h, h'] with t ht ht'
    intro d hd u hu β hβ D hD
    rcases Finset.mem_insert.mp hd with rfl | hm
    · exact ht u hu β (le_min_iff.mp hβ).1 D (max_le_iff.mp hD).1
    · exact ht' d hm u hu β (le_min_iff.mp hβ).2 D (max_le_iff.mp hD).2

/-- Li §2.4, Lemma 2.6. The mean of the absolute value on every open
dyadic annular product of a finite family of charts is uniformly
bounded. Both the integral and the positive finite normalizing mass are
taken in the independent Cartesian coordinates. -/
theorem lemma_2_6_by_parts (hg : G.HasPotentials) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 4)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ S.model.atlas) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ c ∈ s, ∀ u, S.Normalized t u → ∀ w ∈ c.coreDomain, c.map w ∈ S.fibre t →
        0 < logMeasure c.p c.q (dyadicScale w ρ) ∧ logMeasure c.p c.q (dyadicScale w ρ) < ⊤ ∧
          (∫⁻ z in dyadicScale w ρ, (u (c.scalePoint t z)).abs ∂logMeasure c.p c.q) ≤
            ENNReal.ofReal C * logMeasure c.p c.q (dyadicScale w ρ) := by
  have hb : BoxBound S (fun _ v => v.abs) := by
    intro c hc
    obtain ⟨A, hA, h⟩ := hg.uniform_abs_boxes hc
    exact ⟨1, A, zero_lt_one, hA, h⟩
  obtain ⟨α, C, -, hC, h⟩ := finite_dyadic hb (fun _ _ => le_rfl) hρ hρ' s hs
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro t ht ht' c hc u hu
  exact hd (y := t) (by rwa [dist_zero_right]) (norm_pos_iff.mp ht) c hc u hu α le_rfl C le_rfl

end UniformSkoda.Snc
