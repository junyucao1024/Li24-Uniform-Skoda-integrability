module

public import UniformSkoda.Integration.Inset

/-!
# From the L¹ estimate of Lemma 2.6 to Corollary 2.8 at a chart margin

A full annulus supplies a high point by its mean L¹ bound. Use the
fixed-domain Skoda estimate on the same compact set as the original
grid cell. This also treats truncated cells with arbitrarily small volume.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Snc.Family.AmbientMetric.HasPotentials

open MeasureTheory Metric Integration
open scoped ENNReal

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {G : S.AmbientMetric} {c : Chart X} {ε ρ : ℝ}

/-- Recover a lower bound at one point in every full period box centred
in the core. The measure is the actual logarithmic measure of Lemma 2.6. -/
theorem high_of_lemma_2_6 (hg : G.HasPotentials) (hc : c ∈ S.model.atlas) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ r, (∀ j, (c.p : ℝ) + 4 ≤ depth (c.length t) r j) →
        ∃ z ∈ logBox c.p c.q, ((-H : ℝ) : EReal) ≤ u (c.lift t (shift c.q r + z)) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := Snc.lemma_2_6_by_parts hg
    (by norm_num : 0 < (1:ℝ)/4) le_rfl {c} (by simpa using hc)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)]
    with t ht hsmall
  intro u hu r hr
  let ζ := shift c.q r
  have he : radial ζ = r := by funext j; simp [ζ,radial,shift]
  have hz : ζ ∈ innerBox c.p c.q (c.length t) :=
    ⟨he.symm ▸ hr,fun j => by simp [ζ,shift,Real.pi_pos.le],by simp [ζ,shift]⟩
  have hw := c.logParam_mem_coreDomain ht hz
  have hwt := S.model.lift_mem_fibre hc ht (z := ζ)
    ⟨fun j => lt_of_lt_of_le (by positivity) (hz.1 j),hz.2.2.trans_lt (by norm_num)⟩
  have ha := h t (norm_pos_iff.mpr ht) (mem_ball_zero_iff.mp hsmall) c
    (Finset.mem_singleton_self c) u hu _ hw hwt
  have hp : 0 < (2 : ℝ) := two_pos
  rw [dyadicScale_logParam,he,logMeasure_annularScale _ _ hp,lintegral_annularScale _ hp] at ha
  simp only [Chart.scalePoint_polarProjection] at ha
  obtain ⟨z,hz',hzu⟩ := point_of_average hC (measurable_annularLogBox _ _ _ _)
    ha.1 ha.2.1 ha.2.2
  have h₂ : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact ⟨z,annularLogBox_subset_logBox _ _ h₂ hp le_rfl hz',hzu⟩

theorem margin_high (hg : G.HasPotentials) (hc : c ∈ S.model.atlas) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      Margin.High (c.length t) ε ρ (2 * ((c.p : ℝ) + 4) + 1) H (u ∘ c.lift t) := by
  obtain ⟨H,hH,he⟩ := hg.high_of_lemma_2_6 hc
  refine ⟨H,hH,?_⟩
  filter_upwards [he,c.eventually_length 4] with t ht ht'
  intro u hu i y hy hi
  obtain ⟨z,hz,hzu⟩ := ht u hu _ (inset_core ht'.1 hy hi)
  refine ⟨_,inset_box hz i,?_⟩
  have hs : shift c.q (y + inset i) = shift c.q y + shift c.q (inset i) := by
    ext <;> simp [shift]
  rwa [hs,add_assoc] at hzu

/-- Corollary 2.8 in the form used in (4). Divide by no cell volume
here, since the cover truncates some of the cells at the chart margin. -/
theorem corollary_2_8_at_margin (hg : G.HasPotentials) (hc : c ∈ S.model.atlas)
    (hε : 0 < ε) (hρ : ρ < 1) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ β ≤ α, ∀ r, (∀ j, 0 ≤ depth (c.length t) r j) →
        (∫⁻ z in marginScale c.q (c.length t) ε ρ (c.p+1) r,
          Skoda.exponentialWeight β (u (c.lift t z))) ≤ ENNReal.ofReal A := by
  obtain ⟨α,A,hα,hA,h⟩ := S.model.uniform_marginScale_of_high hc (N := S.Normalized)
    (fun ht hu => hu.model ht) (hg.margin_high hc) hε hρ
    (by positivity : 0 ≤ (c.p : ℝ) + 4)
  refine ⟨α,A,hα,hA,?_⟩
  filter_upwards [h] with t ht
  intro u hu β hβ r hr
  refine (lintegral_mono_set ?_).trans (ht u hu β hβ r hr).2
  exact fun z hz => ⟨fun j => ⟨(hz.1 j).1,(hz.1 j).2.trans (by linarith)⟩,hz.2⟩

/-- Specialize the margin estimate to whole logarithmic boxes. -/
theorem full_boxes_of_lemma_2_6 (hg : G.HasPotentials) (hc : c ∈ S.model.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ r, (∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) r i) →
        (∫⁻ z in logBox c.p c.q,
          Skoda.exponentialWeight α (u (c.lift t (shift c.q r + z)))) ≤ ENNReal.ofReal A := by
  obtain ⟨α,A,hα,hA,h⟩ := hg.corollary_2_8_at_margin hc zero_lt_one
    (by norm_num : (1:ℝ)/4 < 1)
  refine ⟨α,A,hα,hA,?_⟩
  filter_upwards [h] with t ht
  intro u hu r hr
  let := logSpace_haar c.p c.q
  have he := (measurePreserving_add_left MeasureTheory.volume (shift c.q r)).setLIntegral_comp_emb
    (measurableEmbedding_addLeft _) (fun z => Skoda.exponentialWeight α (u (c.lift t z)))
    (logBox c.p c.q)
  rw [he]
  exact (lintegral_mono_set (full_box_subset hr)).trans
    (ht u hu α le_rfl r (fun j => le_trans (by positivity) (hr j)))

end UniformSkoda.Snc.Family.AmbientMetric.HasPotentials
