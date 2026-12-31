module

public import UniformSkoda.WeightedGrowth
public import UniformSkoda.Transport

/-!
# Selecting the total mass growth from a finite family of charts

Li, §3.1. The least power of the original parameter dominates every
larger power, including any fixed logarithmic correction. At that
power one takes the largest logarithmic exponent. We prove that this
rule gives a two-sided bound and that the two exponents are unique.
Indices belong to the finite covering, so no global labelling of the
branches on a modification is necessary.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

/-- Two-sided mass comparison on some punctured neighbourhood of zero. -/
@[expose] def MassGrowth (V : ℂ → ℝ≥0∞) (e : ℚ) (m : ℕ) : Prop :=
  ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
    ENNReal.ofReal (b * massScale e m t) ≤ V t ∧
      V t ≤ ENNReal.ofReal (B * massScale e m t)

variable {e e' : ℚ} {m m' : ℕ}

/-- Any strict improvement in the power beats a fixed logarithmic loss. -/
theorem massScale_lt_of_power (he : e < e') (m m' : ℕ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), massScale e' m' t < C * massScale e m t := by
  have hexp : (e : ℝ) - (e' : ℝ) < 0 := sub_neg.mpr (by exact_mod_cast he)
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (m' : ℝ) hexp).bound (half_pos hC)
  filter_upwards [self_mem_nhdsWithin, tendsto_logLength.eventually (eventually_ge_atTop 1),
    tendsto_norm_nhdsNE_zero.eventually h] with t ht hL hlog
  have ht' := norm_pos_iff.mpr (show t ≠ 0 from ht)
  have hn : Real.log ‖t‖ ≤ 0 := by unfold logLength at hL; linarith
  have hpos := Real.rpow_pos_of_pos ht' ((e : ℝ) - (e' : ℝ))
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hpos.le,
    abs_of_nonpos hn] at hlog
  have haux : logLength t ^ m' < C * (‖t‖ ^ ((e : ℝ) - (e' : ℝ))) :=
    hlog.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hC) hpos)
  rw [Real.rpow_sub ht'] at haux
  unfold massScale
  calc
    _ < ‖t‖ ^ (e' : ℝ) * (C * (‖t‖ ^ (e : ℝ) / ‖t‖ ^ (e' : ℝ))) :=
      mul_lt_mul_of_pos_left haux (Real.rpow_pos_of_pos ht' _)
    _ = C * (‖t‖ ^ (e : ℝ) * 1) := by
      have hne := (Real.rpow_pos_of_pos ht' (e' : ℝ)).ne'
      field_simp
    _ ≤ _ := by gcongr; exact one_le_pow₀ hL

/-- For a fixed power, a strict difference of logarithmic orders absorbs
an arbitrary constant comparison. -/
theorem massScale_lt_of_log (e : ℚ) (hm : m' < m) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), massScale e m' t < C * massScale e m t := by
  filter_upwards [self_mem_nhdsWithin, tendsto_logLength.eventually (eventually_ge_atTop 1),
    tendsto_logLength.eventually (eventually_gt_atTop (1/C))] with t ht hL hL'
  have ht' := norm_pos_iff.mpr (show t ≠ 0 from ht)
  have h' := (div_lt_iff₀ hC).mp hL'
  unfold massScale
  rw [mul_left_comm C]
  apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos ht' _)
  calc
    _ < logLength t ^ m' * (logLength t * C) :=
      lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans_le hL) _) h'
    _ = C * logLength t ^ (m' + 1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hm) hC.le

theorem massScale_eventually_le (he : e ≤ e') (hm : e = e' → m' ≤ m) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), massScale e' m' t ≤ massScale e m t := by
  rcases he.eq_or_lt with rfl | he
  · filter_upwards [tendsto_logLength.eventually (eventually_ge_atTop 1)] with t hL
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (hm rfl))
      (Real.rpow_nonneg (norm_nonneg _) _)
  · filter_upwards [massScale_lt_of_power he m m' zero_lt_one] with t ht
    simpa using ht.le

private theorem MassGrowth.not_dominated {V : ℂ → ℝ≥0∞}
    (h : MassGrowth V e m) (h' : MassGrowth V e' m')
    (hlt : ∀ C : ℝ, 0 < C → ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      massScale e' m' t < C * massScale e m t) : False := by
  obtain ⟨b, _, hb, _, hlo⟩ := h
  obtain ⟨_, B, _, hB, hup⟩ := h'
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, h₁, h₂, h₃, ht, hL⟩ := (hlo.and (hup.and ((hlt (b / B) (div_pos hb hB)).and
    (hne.and (tendsto_logLength.eventually (eventually_gt_atTop 0)))))).exists
  have hpos := massScale_pos (show t ≠ 0 from ht) hL e' m'
  have hle := (ENNReal.ofReal_le_ofReal_iff (mul_pos hB hpos).le).mp (h₁.1.trans h₂.2)
  rw [div_mul_eq_mul_div, lt_div_iff₀ hB, mul_comm _ B] at h₃
  exact h₃.not_ge hle

/-- The exponents are intrinsic to the unnormalized mass function. -/
theorem MassGrowth.unique {V : ℂ → ℝ≥0∞} (h : MassGrowth V e m) (h' : MassGrowth V e' m') :
    e = e' ∧ m = m' := by
  have he : e = e' := by
    rcases lt_trichotomy e e' with hl | he | hg
    · exact (h.not_dominated h' fun _ hC => massScale_lt_of_power hl _ _ hC).elim
    · exact he
    · exact (h'.not_dominated h fun _ hC => massScale_lt_of_power hg _ _ hC).elim
  subst e'
  exact ⟨rfl, le_antisymm
    (le_of_not_gt fun hg => h.not_dominated h' fun _ hC => massScale_lt_of_log _ hg hC)
    (le_of_not_gt fun hl => h'.not_dominated h fun _ hC => massScale_lt_of_log _ hl hC)⟩

/-- The least power and then greatest log order occur on one member
of a fixed finite family. This member alone supplies the lower bound. -/
theorem mass_growth_of_cover {ι Y : Type*} [MeasurableSpace Y]
    {N : ℕ} (hN : 0 < N) (s : Finset ι) (hs : s.Nonempty) (P : ι → ℂ → Set Y)
    (vol : ℂ → Measure Y) (E : ι → ℚ) (M : ι → ℕ)
    (hcover : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), vol (τ ^ N) univ ≤ vol (τ ^ N) (⋃ i ∈ s, P i τ))
    (hmass : ∀ i ∈ s, ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal (b * massScale (E i) (M i) (τ ^ N)) ≤ vol (τ ^ N) (P i τ) ∧
      vol (τ ^ N) (P i τ) ≤ ENNReal.ofReal (B * massScale (E i) (M i) (τ ^ N))) :
    ∃ i ∈ s, (∀ j ∈ s, E i ≤ E j ∧ (E i = E j → M j ≤ M i)) ∧
      MassGrowth (fun t => vol t univ) (E i) (M i) := by
  classical
  obtain ⟨k, hk, hmin⟩ := s.exists_min_image E hs
  obtain ⟨i, hi, hmax⟩ := (s.filter (fun j => E j = E k)).exists_max_image M
    ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
  obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
  have hsel (j : ι) (hj : j ∈ s) : E i ≤ E j ∧ (E i = E j → M j ≤ M i) := by
    rw [he]
    exact ⟨hmin j hj, fun h => hmax j (Finset.mem_filter.mpr ⟨hj, h.symm⟩)⟩
  choose! b B hb hB h using hmass
  have hsum := Finset.sum_pos hB hs
  refine ⟨i, hi, hsel, b i, ∑ j ∈ s, B j, hb i hi, hsum, ?_⟩
  have hu : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ j ∈ s, massScale (E j) (M j) t ≤ massScale (E i) (M i) t :=
    (eventually_all_finset s).mpr fun j hj => massScale_eventually_le (hsel j hj).1 (hsel j hj).2
  have hp : ∀ᶠ t in 𝓝[≠] (0 : ℂ), 0 < massScale (E i) (M i) t := by
    filter_upwards [self_mem_nhdsWithin, tendsto_logLength.eventually (eventually_gt_atTop 0)]
      with t ht hL
    exact massScale_pos ht hL _ _
  have hpow := tendsto_pow_punctured hN
  have hτ : ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal (b i * massScale (E i) (M i) (τ ^ N)) ≤ vol (τ ^ N) univ ∧
      vol (τ ^ N) univ ≤ ENNReal.ofReal ((∑ j ∈ s, B j) * massScale (E i) (M i) (τ ^ N)) := by
    filter_upwards [hcover, (eventually_all_finset s).mpr h, hpow.eventually hu,
      hpow.eventually hp] with τ hcov hloc hcomp hpos
    refine ⟨(hloc i hi).1.trans (measure_mono (subset_univ _)), ?_⟩
    apply (hcov.trans (measure_biUnion_finset_le s _)).trans
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
      (fun j hj => (mul_pos (hB j hj) hpos).le)]
    refine Finset.sum_le_sum fun j hj => (hloc j hj).2.trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hcomp j hj) (hB j hj).le)
  obtain ⟨δ, hδ, hroot⟩ := small_pow_roots hN hτ
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hδ), self_mem_nhdsWithin]
    with t ht ht0
  obtain ⟨τ, rfl, h⟩ := hroot t (norm_pos_iff.mpr ht0) (mem_ball_zero_iff.mp ht)
  exact h

/-- The exponents of the full mass are attained by a single chart.
This keeps the integer order of the total form available after descent. -/
theorem Model.mass_growth_attained {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y]
    (M : Model X) (F : X → Y) (vol : ℂ → Measure Y) (fibre : ℂ → Set Y)
    {N : ℕ} (hN : 0 < N)
    (hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (fibre t).Nonempty)
    (hsupp : ∀ᶠ t in 𝓝[≠] (0 : ℂ), vol t (fibre t)ᶜ = 0)
    (hF : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), SurjOn F (M.fibre τ) (fibre (τ ^ N)))
    (E : Chart X → ℚ) (m : Chart X → ℕ)
    (hmass : ∀ c ∈ M.atlas, ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      let V := vol (τ ^ N) (F '' (M.fibre τ ∩ c.core))
      ENNReal.ofReal (b * massScale (E c) (m c) (τ ^ N)) ≤ V ∧
        V ≤ ENNReal.ofReal (B * massScale (E c) (m c) (τ ^ N))) :
    ∃ c ∈ M.atlas, MassGrowth (fun t => vol t univ) (E c) (m c) := by
  classical
  obtain ⟨s, hs, hcov⟩ := M.finite_cover
  have hpow := tendsto_pow_punctured hN
  have hs' : s.Nonempty := by
    obtain ⟨τ, hcover, hsurj, y, hy⟩ := (hcov.and (hF.and (hpow.eventually hne))).exists
    obtain ⟨x, hx, _⟩ := hsurj hy
    obtain ⟨c, hc, _⟩ := mem_iUnion₂.mp (hcover hx)
    exact ⟨c, hc⟩
  let P := fun (c : Chart X) (τ : ℂ) => F '' (M.fibre τ ∩ c.core)
  have hu : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), vol (τ ^ N) univ ≤ vol (τ ^ N) (⋃ c ∈ s, P c τ) := by
    filter_upwards [hcov, hF, hpow.eventually hsupp] with τ hcover hsurj hnull
    apply le_trans (b := vol (τ ^ N) (fibre (τ ^ N)))
    · simpa [hnull] using measure_union_le (μ := vol (τ ^ N)) (fibre (τ ^ N)) (fibre (τ ^ N))ᶜ
    apply measure_mono
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hsurj hy
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion₂.mpr ⟨c, hc, x, ⟨hx, hxc⟩, rfl⟩
  obtain ⟨c, hc, -, h⟩ := mass_growth_of_cover hN s hs' P vol E m hu
    (fun c hc => hmass c (hs c hc))
  exact ⟨c, hs c hc, h⟩

/-- Application to a ramified model. The cover and one chart giving the
dominant power and log order are chosen from the data of the model. -/
theorem Model.mass_growth_of_core_growth {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y]
    (M : Model X) (F : X → Y) (vol : ℂ → Measure Y) (fibre : ℂ → Set Y)
    {N d : ℕ} (hN : 0 < N)
    (hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (fibre t).Nonempty)
    (hsupp : ∀ᶠ t in 𝓝[≠] (0 : ℂ), vol t (fibre t)ᶜ = 0)
    (hF : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), SurjOn F (M.fibre τ) (fibre (τ ^ N)))
    (hmass : ∀ c ∈ M.atlas, ∃ (e : ℚ) (m : ℕ), m < d ∧
      ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
        let V := vol (τ ^ N) (F '' (M.fibre τ ∩ c.core))
        ENNReal.ofReal (b * massScale e m (τ ^ N)) ≤ V ∧
          V ≤ ENNReal.ofReal (B * massScale e m (τ ^ N))) :
    ∃ (e : ℚ) (m : ℕ), m < d ∧ MassGrowth (fun t => vol t univ) e m := by
  choose! E m hm hlocal using hmass
  obtain ⟨c, hc, h⟩ := M.mass_growth_attained F vol fibre hN hne hsupp hF E m hlocal
  exact ⟨E c, m c, hm c hc, h⟩

/-- Any lower bound from a chart, including one outside the finite
cover used to calculate the mass, is dominated by the global order. -/
theorem MassGrowth.compare_lower {V : ℂ → ℝ≥0∞} (h : MassGrowth V e m)
    {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : 0 < b)
    (hlo : ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal (b * massScale e' m' (τ ^ N)) ≤ V (τ ^ N)) :
    e ≤ e' ∧ (e = e' → m' ≤ m) := by
  obtain ⟨_, B, _, hB, hup⟩ := h
  have hn : ¬ ∀ᶠ t in 𝓝[≠] (0 : ℂ), massScale e m t < b / B * massScale e' m' t := by
    intro hlt
    have ht : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
    obtain ⟨τ, hl, hu, hlt, ht, hL⟩ := (hlo.and ((tendsto_pow_punctured hN).eventually
      (hup.and (hlt.and (ht.and (tendsto_logLength.eventually (eventually_gt_atTop 0))))))).exists
    have hpos := massScale_pos ht hL e m
    have hle := (ENNReal.ofReal_le_ofReal_iff (mul_pos hB hpos).le).mp (hl.trans hu.2)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hB, mul_comm _ B] at hlt
    exact hlt.not_ge hle
  refine ⟨le_of_not_gt fun hg => hn (massScale_lt_of_power hg _ _ (div_pos hb hB)), ?_⟩
  rintro rfl
  exact le_of_not_gt fun hg => hn (massScale_lt_of_log _ hg (div_pos hb hB))

theorem MassGrowth.positive_finite {V : ℂ → ℝ≥0∞} {e : ℚ} {m : ℕ} (h : MassGrowth V e m) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), 0 < V t ∧ V t < ⊤ := by
  obtain ⟨b, B, hb, -, h⟩ := h
  filter_upwards [self_mem_nhdsWithin, h, tendsto_logLength.eventually
    (eventually_gt_atTop 0)] with t ht hmass hL
  exact ⟨(ENNReal.ofReal_pos.mpr (mul_pos hb (massScale_pos ht hL _ _))).trans_le hmass.1,
    hmass.2.trans_lt ENNReal.ofReal_lt_top⟩

end UniformSkoda
