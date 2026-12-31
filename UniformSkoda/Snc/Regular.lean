module

public import UniformSkoda.Snc.RegularVolume

/-!
# Li's Lemma 2.3 and Proposition 2.4 on the regular strata

The two conclusions in (3) hold simultaneously on all components of
an SNC family, with arbitrarily small fixed adapted radii. We also give
the nonnegative absolute and exponential integral bounds and exclude
infinite values almost everywhere before using the real integral.
The analytic input is the direct propagation of slice bounds.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc

/-- Recover the signed integral only after proving that both infinite
values lie in a null set. The absolute bound is taken in `ℝ≥0∞`. -/
theorem signed_integral_of_abs {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {u : X → EReal} {A : ℝ} (hA : 0 ≤ A) (hu : AEMeasurable u ν)
    (hb : (∫⁻ x, (u x).abs ∂ν) ≤ ENNReal.ofReal A) :
    (∀ᵐ x ∂ν, ((u x).toReal : EReal) = u x) ∧
      Integrable (fun x => (u x).toReal) ν ∧ -A ≤ ∫ x, (u x).toReal ∂ν := by
  have hfinite := ae_lt_top' (Family.measurable_ereal_abs.comp_aemeasurable hu)
    (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hae : ∀ᵐ x ∂ν, ((u x).toReal : EReal) = u x := by
    filter_upwards [hfinite] with x hx
    change (u x).abs < ∞ at hx
    exact EReal.coe_toReal (fun h => by simp [h] at hx) (fun h => by simp [h] at hx)
  have hnorm : (∫⁻ x, ENNReal.ofReal ‖(u x).toReal‖ ∂ν) ≤ ENNReal.ofReal A := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hb
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, ← EReal.abs_def, hx]
  refine ⟨hae, ⟨hu.ereal_toReal.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr
    (hnorm.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  have hi := (norm_integral_le_lintegral_norm (μ := ν) (fun x => (u x).toReal)).trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm).trans_eq (ENNReal.toReal_ofReal hA))
  exact (abs_le.mp hi).1

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [MeasurableSpace X] [BorelSpace X]
    [Fintype I] {d : ℕ} {S : Family E X I d} {ρ : Finset I → ℝ} {μ : ℂ → Measure X}

/-- Li §2.3, (3) for prescribed adapted radii retaining one central
point per stratum. This also applies to a background Hermitian volume
by `Family.HermitianVolume.regularVolume`. -/
theorem proposition_2_4_of_radii (hρ : S.AdaptedRadii ρ)
    (hne : ∀ J ∈ S.strata, (S.fibre 0 ∩ S.region ρ J).Nonempty)
    (hμ : S.RegularVolume μ) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      S.fibre t ⊆ ⋃ J ∈ S.strata, S.region ρ J ∧
      (∀ J ∈ S.strata, (S.fibre t ∩ S.region ρ J).Nonempty) ∧
      ∀ u, S.Normalized t u → ∀ i,
        ((-C : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) ∧
        (∀ᵐ x ∂(μ t).restrict (S.fibre t ∩ S.region ρ {i}), ((u x).toReal : EReal) = u x) ∧
        IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (μ t) ∧
        -C ≤ (∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂μ t) ∧
        (∫⁻ x in S.fibre t ∩ S.region ρ {i}, (u x).abs ∂μ t) ≤ ENNReal.ofReal C ∧
        (∫⁻ x in S.fibre t ∩ S.region ρ {i}, Skoda.exponentialWeight α (u x) ∂μ t) ≤
          ENNReal.ofReal C := by
  obtain ⟨H, _, hh⟩ := S.eventually_high_regions hne
  obtain ⟨α, A, hα, hA, h⟩ := hμ.uniform_regions hρ
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((S.eventually_region_cover hρ.1).and (hh.and h)))
  refine ⟨δ, α, max H A, hδ, hα, lt_max_of_lt_right hA, ?_⟩
  intro t ht ht'
  obtain ⟨hc, hs, hi⟩ := hd (y := t) (by rwa [dist_zero_right]) (norm_pos_iff.mp ht)
  refine ⟨hc, fun J hJ => (hs J hJ).1, ?_⟩
  intro u hu i
  obtain ⟨x, hx, hb⟩ := (hs {i} (S.singleton_mem_strata i)).2 u hu
  obtain ⟨h₁, h₂⟩ := hi u hu i
  obtain ⟨hae, hint, hl⟩ := signed_integral_of_abs hA.le
    ((hu.aemeasurable (μ t)).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)) h₁
  exact ⟨(EReal.coe_le_coe_iff.mpr (neg_le_neg (le_max_left H A))).trans
    (hb.trans (le_sSup (mem_image_of_mem _ hx))), hae, hint,
    (neg_le_neg (le_max_right H A)).trans hl,
    h₁.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)),
    h₂.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩

/-- Li §2.3, Proposition 2.4. Choose the radii as small as desired
before specifying a continuous background density, the small fibre
or the normalized potential. All regions cover and meet that fibre.
For all branches simultaneously, this gives both estimates (3) and
a local exponential integral bound. -/
theorem proposition_2_4 (S : Family E X I d) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Finset I → ℝ, S.AdaptedRadii ρ ∧ (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧
      (∀ J ∈ S.strata, (S.fibre 0 ∩ S.region ρ J).Nonempty) ∧
      ∀ μ : ℂ → Measure X, S.RegularVolume μ →
      ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
        S.fibre t ⊆ ⋃ J ∈ S.strata, S.region ρ J ∧
        (∀ J ∈ S.strata, (S.fibre t ∩ S.region ρ J).Nonempty) ∧
        ∀ u, S.Normalized t u → ∀ i,
          ((-C : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) ∧
          (∀ᵐ x ∂(μ t).restrict (S.fibre t ∩ S.region ρ {i}), ((u x).toReal : EReal) = u x) ∧
          IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (μ t) ∧
          -C ≤ (∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂μ t) ∧
          (∫⁻ x in S.fibre t ∩ S.region ρ {i}, (u x).abs ∂μ t) ≤ ENNReal.ofReal C ∧
          (∫⁻ x in S.fibre t ∩ S.region ρ {i}, Skoda.exponentialWeight α (u x) ∂μ t) ≤
            ENNReal.ofReal C := by
  obtain ⟨ρ, hρ, hle, hne⟩ := S.exists_regular_radii hε
  exact ⟨ρ, hρ, fun J => ⟨hρ.1 J, hle J⟩, hne,
    fun _ hμ => proposition_2_4_of_radii hρ hne hμ⟩

/-- Li §2.3, Lemma 2.3. A normalized potential forces the fibre to
be nonempty. Any component label supplied by the covering then works. -/
theorem lemma_2_3 (S : Family E X I d) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Finset I → ℝ, S.AdaptedRadii ρ ∧ (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧
      ∀ μ : ℂ → Measure X, S.RegularVolume μ →
      ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
        ∀ u, S.Normalized t u → ∃ i,
          ((-C : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) ∧
          (∀ᵐ x ∂(μ t).restrict (S.fibre t ∩ S.region ρ {i}), ((u x).toReal : EReal) = u x) ∧
          IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (μ t) ∧
          -C ≤ (∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂μ t) ∧
          (∫⁻ x in S.fibre t ∩ S.region ρ {i}, (u x).abs ∂μ t) ≤ ENNReal.ofReal C := by
  obtain ⟨ρ, hρ, hle, _, h⟩ := proposition_2_4 S hε
  refine ⟨ρ, hρ, hle, fun μ hμ => ?_⟩
  obtain ⟨δ, _, C, hδ, _, hC, hest⟩ := h μ hμ
  refine ⟨δ, C, hδ, hC, fun t ht ht' u hu => ?_⟩
  obtain ⟨hcov, _, hb⟩ := hest t ht ht'
  have hn : (S.fibre t).Nonempty := by
    by_contra he
    have hsup := hu.2.1
    rw [Set.not_nonempty_iff_eq_empty.mp he, image_empty, sSup_empty] at hsup
    exact EReal.bot_ne_zero hsup
  obtain ⟨x, hx⟩ := hn
  obtain ⟨J, hJ, _⟩ := mem_iUnion₂.mp (hcov hx)
  obtain ⟨i, _⟩ := (S.mem_strata.mp hJ).1
  obtain ⟨hs, hae, hi, hl, habs, _⟩ := hb u hu i
  exact ⟨i, hs, hae, hi, hl, habs⟩

end UniformSkoda.Snc
