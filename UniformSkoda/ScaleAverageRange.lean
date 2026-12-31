module

public import UniformSkoda.ScaleAverage
public import UniformSkoda.ScaleAverageGrid

/-!
# Scale averages for comparable radii and arbitrary chart margins

Li, §2.4 Lemma 2.6 and §2.5 Corollary 2.8. Here comparability means
containment between products with two fixed positive widths. The scale
may meet the edge of the smaller product chart as long as it retains an
inner product of the prescribed size. A single pair of constants works
for the whole range of widths and a finite set of adapted charts.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

variable {p q : ℕ} {b B ρ R : ℝ}

/-- An open product scale with specified inner width, contained in a
bounded enlargement within the chart. Endpoints can be included or
excluded from the intermediate region. -/
@[expose] def ComparableScale (s : ℂ) (r : Fin p → ℝ) (b B ρ R : ℝ)
    (Q : Set (LogSpace p q)) : Prop :=
  annularScale q r b ρ ⊆ Q ∧ Q ⊆ annularScale q r B 1 ∩ cartesianMargin p q s R

theorem annularScale_mono (r : Fin p → ℝ) (hb : 0 < b) (h : b ≤ B) (hρ : ρ ≤ R) :
    annularScale q r b ρ ⊆ annularScale q r B R := by
  intro z hz
  exact ⟨fun j => ⟨(div_le_div_of_nonneg_left (Real.exp_pos _).le hb h).trans_lt (hz.1 j).1,
    (hz.1 j).2.trans_le (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)⟩, hz.2.trans_le hρ⟩

theorem annularLogBox_volume_lt_top (p q : ℕ) (hb : 1 < b) (ρ : ℝ) :
    volume (annularLogBox p q b ρ) < ⊤ := by
  let := logSpace_haar p q
  let R := Real.log b + Real.pi + |ρ|
  have hlog := Real.log_pos hb
  have hR : 0 ≤ R := by unfold R; positivity
  refine (measure_mono ?_).trans_lt (isCompact_closedBall (0 : LogSpace p q) R).measure_lt_top
  intro z hz
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  refine ⟨?_, hz.2.le.trans (by unfold R; linarith [le_abs_self ρ, Real.pi_pos])⟩
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro j
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (hz.1 j).1.le (hz.1 j).2).trans (le_add_of_nonneg_right (abs_nonneg ρ)))

private theorem centre_depth {s : ℂ} (hs : s ≠ 0) {r : Fin p → ℝ} {Q : Set (LogSpace p q)}
    (hQ : ComparableScale s r b B ρ R Q) (hb : 1 < b) (hρ : 0 < ρ)
    (hR : 0 < R) (hR' : R < 1) (i : Option (Fin p)) : 0 ≤ depth (logLength s) r i := by
  have hcent : polarProjection (shift q r) ∈ annularScale q r b ρ := by
    rw [mem_annularScale_polarProjection_iff r (zero_lt_one.trans hb)]
    exact ⟨fun j => by simpa [shift] using Real.log_pos hb, by simpa [shift] using hρ⟩
  have hm : shift q r ∈ marginBox p q (logLength s) (-Real.log R) R := by
    rw [← preimage_cartesianMargin_inter_angularBox p q hs hR]
    exact ⟨(hQ.2 (hQ.1 hcent)).2, fun j => by simpa [shift] using Real.pi_pos.le⟩
  have hr : radial (shift q r) = r := by funext j; simp [radial, shift]
  simpa only [hr] using (neg_pos.mpr (Real.log_neg hR hR')).le.trans (hm.1 i)

private theorem depth_dist {T : ℝ} {r : Fin p → ℝ} {ζ : LogSpace p q}
    (hB : 1 < B) (hz : polarProjection ζ ∈ annularScale q r B 1) (i : Option (Fin p)) :
    |depth T (radial ζ) i - depth T r i| ≤ (p + 1 : ℝ) * Real.log B := by
  have hj := ((mem_annularScale_polarProjection_iff r (zero_lt_one.trans hB) ζ).mp hz).1
  have hlog := Real.log_pos hB
  cases i with
  | some j =>
    exact (hj j).le.trans (le_mul_of_one_le_left hlog.le (by simp))
  | none =>
    rw [depth_none, depth_none, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h := Finset.sum_le_card_nsmul Finset.univ (fun j => |r j - radial ζ j|)
      (Real.log B) (fun j _ => by rw [abs_sub_comm]; exact (hj j).le)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h.trans (by linarith)

private theorem integral_comparison {s : ℂ} (hs : s ≠ 0) {r : Fin p → ℝ}
    {Q : Set (LogSpace p q)} (hQ : ComparableScale s r b B ρ R Q) (hB : 1 < B)
    (hR : 0 < R) (f : LogSpace p q → ℝ≥0∞) :
    (∫⁻ z in Q, f z ∂logMeasure p q) ≤
      ∫⁻ ζ in marginScale q (logLength s) (-Real.log R) R ((p + 1 : ℝ) * Real.log B) r,
        f (polarProjection ζ) := by
  let S := annularScale q r B 1 ∩ cartesianMargin p q s R
  have hm : MeasurableSet S :=
    (isOpen_annularScale q r B 1).measurableSet.inter (measurableSet_cartesianMargin p q s R)
  have hfin : ∀ᵐ z ∂(volume.restrict S), polarDensity z < ⊤ := by
    filter_upwards [ae_restrict_mem hm] with z hz
    exact ENNReal.prod_lt_top fun j _ => ENNReal.inv_lt_top.mpr
      (pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr
        (norm_pos_iff.mpr (hz.2.1 j)))))
  apply (lintegral_mono_set hQ.2).trans
  rw [logMeasure, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable
    volume measurable_polarDensity f hm hfin]
  change (∫⁻ z in S, polarDensity z * f z) ≤ _
  rw [← lintegral_polarProjection_restrict hm f]
  apply lintegral_mono_set
  intro ζ hζ
  have h : ζ ∈ marginBox p q (logLength s) (-Real.log R) R := by
    rw [← preimage_cartesianMargin_inter_angularBox p q hs hR]
    exact ⟨hζ.1.2, hζ.2⟩
  exact ⟨fun j => ⟨h.1 j, depth_dist hB hζ.1.1 j⟩, h.2⟩

namespace Model

variable {X : Type*} [TopologicalSpace X] [T2Space X] {M : Model X} {c : Chart X}

private theorem chart_average_comparable (hc : c ∈ M.atlas)
    (hb : 1 < b) (hB : 1 < B) (hρ : 0 < ρ) (hR : 0 < R) (hR' : R < 1) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ u, M.Normalized t u → ∀ β ≤ α, ∀ D ≥ C, ∀ r Q,
        ComparableScale (t / c.a) r b B ρ R Q → c.AverageBound t u β D Q := by
  have hε := neg_pos.mpr (Real.log_neg hR hR')
  obtain ⟨α, A, hα, hA, hs⟩ := M.uniform_marginScale hc hε hR'
    (mul_nonneg (by positivity : 0 ≤ (c.p + 1 : ℝ)) (Real.log_pos hB).le)
  let V := volume (annularLogBox c.p c.q b ρ)
  have hV : 0 < V := annularLogBox_volume_pos _ _ hb hρ
  have hf : V < ⊤ := annularLogBox_volume_lt_top _ _ hb ρ
  have hv := ENNReal.toReal_pos hV.ne' hf.ne
  refine ⟨α, A / V.toReal, hα, div_pos hA hv, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hs] with t ht h
  intro u hu β hβ D hD r Q hQ
  have he := div_ne_zero ht c.a_ne
  have hD' : 0 < D := (div_pos hA hv).trans_le hD
  have hmass : V ≤ logMeasure c.p c.q Q := by
    rw [show V = _ from (logMeasure_annularScale c.q r (zero_lt_one.trans hb) ρ).symm]
    exact measure_mono hQ.1
  have hupper : logMeasure c.p c.q Q < ⊤ := by
    apply (measure_mono (hQ.2.trans inter_subset_left)).trans_lt
    rw [logMeasure_annularScale _ _ (zero_lt_one.trans hB)]
    exact annularLogBox_volume_lt_top _ _ hB 1
  have hbound : ENNReal.ofReal A ≤ ENNReal.ofReal D * logMeasure c.p c.q Q := by
    apply le_trans _ (mul_le_mul_right hmass _)
    rw [← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_mul hD'.le]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hv).mp hD)
  have hbox := h u hu β hβ r (centre_depth he hQ hb hρ hR hR')
  refine ⟨hV.trans_le hmass, hupper, ?_, ?_⟩
  · apply (integral_comparison he hQ hB hR _).trans
    simp only [Chart.scalePoint_polarProjection]
    exact hbox.1.trans hbound
  · apply (integral_comparison he hQ hB hR _).trans
    simp only [Chart.scalePoint_polarProjection]
    exact hbox.2.trans hbound

private theorem finite_comparable
    (hb : 1 < b) (hB : 1 < B) (hρ : 0 < ρ) (hR : 0 < R) (hR' : R < 1)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ M.atlas) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ c ∈ s,
      ∀ u, M.Normalized t u → ∀ β ≤ α, ∀ D ≥ C, ∀ r Q,
        ComparableScale (t / c.a) r b B ρ R Q → c.AverageBound t u β D Q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 1, zero_lt_one, zero_lt_one, .of_forall fun _ _ h => by simp at h⟩
  | @insert c s _ ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨α, A, hα, hA, h⟩ := chart_average_comparable hs.1 hb hB hρ hR hR'
    obtain ⟨γ, C, hγ, hC, h'⟩ := ih hs.2
    refine ⟨min α γ, max A C, lt_min hα hγ, hA.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [h, h'] with t ht ht'
    intro d hd u hu β hβ D hD
    rcases Finset.mem_insert.mp hd with rfl | hm
    · exact ht u hu β (le_min_iff.mp hβ).1 D (max_le_iff.mp hD).1
    · exact ht' d hm u hu β (le_min_iff.mp hβ).2 D (max_le_iff.mp hD).2

/-- Lemma 2.6 and Corollary 2.8 for all scales between two products of
fixed widths in a relatively compact chart. The region and the scale
centre may both depend on the parameter and the potential. -/
theorem uniform_comparable_average
    (hb : 1 < b) (hB : 1 < B) (hρ : 0 < ρ) (hR : 0 < R) (hR' : R < 1)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ M.atlas) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ c ∈ s, ∀ u, M.Normalized t u → ∀ r Q,
        ComparableScale (t / c.a) r b B ρ R Q → c.AverageBound t u α C Q := by
  obtain ⟨α, C, hα, hC, h⟩ := finite_comparable hb hB hρ hR hR' s hs
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨δ, α, C, hδ, hα, hC, ?_⟩
  intro t ht ht' c hc u hu
  exact hd (y := t) (by rwa [dist_zero_right]) (norm_pos_iff.mp ht) c hc u hu α le_rfl C le_rfl

/-- A range of multiplicative radii and transverse radii in arbitrary
relatively compact charts. Only the coordinate inequalities of (4) are
used to decide whether the whole product lies in the chart. -/
theorem uniform_annular_average_range
    (hb : 1 < b) (hB : 1 < B) (hρ : 0 < ρ) (hR : 0 < R) (hR' : R < 1)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ M.atlas) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ c ∈ s, ∀ u, M.Normalized t u → ∀ r, ∀ d ∈ Icc b B, ∀ w ∈ Icc ρ R,
        (∀ z ∈ annularScale c.q r d w, ‖cartesianFibre (t / c.a) z‖ ≤ R) →
          c.AverageBound t u α C (annularScale c.q r d w) := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := uniform_comparable_average hb hB hρ hR hR' s hs
  refine ⟨δ, α, C, hδ, hα, hC, ?_⟩
  intro t ht ht' c hc u hu r d hd w hw hfit
  have hd' := (zero_lt_one.trans hb).trans_le hd.1
  exact h t ht ht' c hc u hu r _ ⟨annularScale_mono r (zero_lt_one.trans hb) hd.1 hw.1,
    fun z hz => ⟨annularScale_mono r hd' hd.2 (hw.2.trans hR'.le) hz,
      ne_zero_of_mem_annularScale hd' hz, hfit z hz⟩⟩

end Model

/-- The dependent radius grows by at most the product of the independent
multiplicative factors. This includes the case of no independent variables. -/
theorem norm_cartesianFibre_none_le {s : ℂ} {ζ z : LogSpace p q}
    (hb : 0 < b) (hz : z ∈ annularScale q (radial ζ) b ρ) :
    ‖(cartesianFibre s z).1 none‖ ≤ b ^ p * ‖(logParam s ζ).1 none‖ := by
  have hp : 0 < ∏ j, ‖z.1 j‖ :=
    Finset.prod_pos fun j _ => norm_pos_iff.mpr (ne_zero_of_mem_annularScale hb hz j)
  apply le_of_mul_le_mul_right _ hp
  have he := congrArg norm ((prod_cartesianFibre s (ne_zero_of_mem_annularScale hb hz)).trans
    (prod_logParam s ζ).symm)
  simp only [Fintype.prod_option, norm_mul, norm_prod] at he
  rw [show (∏ j, ‖z.1 j‖) = ∏ j, ‖(cartesianFibre s z).1 (some j)‖ from rfl, he]
  change _ ≤ b ^ p * ‖(logParam s ζ).1 none‖ * ∏ j, ‖z.1 j‖
  have hprod : (∏ j, ‖(logParam s ζ).1 (some j)‖) ≤ ∏ j, b * ‖z.1 j‖ := by
    refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
    simpa [logParam, Complex.norm_exp, radial, mul_comm] using ((div_lt_iff₀ hb).mp (hz.1 j).1).le
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (by ring)

/-- Explicit relative compactness criterion for open log scales. -/
theorem annularScale_fits {s : ℂ} {ζ z : LogSpace p q} {r : ℝ} (hR : 0 < R)
    (hb : 0 < b) (hr : ‖logParam s ζ‖ ≤ r) (hρ : ρ ≤ R)
    (h₁ : b * r ≤ R) (h₀ : b ^ p * r ≤ R) (hz : z ∈ annularScale q (radial ζ) b ρ) :
    ‖cartesianFibre s z‖ ≤ R := by
  have hn (i) : ‖(logParam s ζ).1 i‖ ≤ r :=
    (norm_le_pi_norm _ i).trans ((norm_fst_le _).trans hr)
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hR.le]
  refine ⟨?_, hz.2.le.trans hρ⟩
  rintro (_ | j)
  · exact (norm_cartesianFibre_none_le hb hz).trans
      ((mul_le_mul_of_nonneg_left (hn none) (pow_nonneg hb.le _)).trans h₀)
  · have h : Real.exp (-radial ζ j) ≤ r := by
      simpa [logParam, Complex.norm_exp, radial] using hn (some j)
    exact (hz.1 j).2.le.trans ((mul_le_mul_of_nonneg_left h hb.le).trans h₁)

/-- The full dyadic product and its enlargement in one estimate.
The nested products in Li §§2.4–2.5 use factors 2 and 4 and
transverse radii r and 2r. -/
theorem Model.uniform_nested_average {X : Type*} [TopologicalSpace X] [T2Space X]
    {M : Model X} (hρ : 0 < ρ) (hR : 0 < R) (hR' : R < 1)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ M.atlas) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ c ∈ s, ∀ u, M.Normalized t u → ∀ r ≥ ρ, 4 * r ≤ R → 4 ^ c.p * r ≤ R →
        ∀ w : Ambient c.p c.q, ‖w‖ ≤ r → c.map w ∈ M.fibre t →
          c.AverageBound t u α C (dyadicScale w r) ∧
          c.AverageBound t u α C (annularScale c.q
            (fun j => -Real.log ‖w.1 (some j)‖) 4 (2 * r)) := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := Model.uniform_annular_average_range
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 4) hρ hR hR' s hs
  refine ⟨δ, α, C, hδ, hα, hC, ?_⟩
  intro t ht ht' c hc u hu r hr h₁ h₀ w hw hf
  have hw' : w ∈ ball 0 1 := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨ζ, rfl, -⟩ := M.exists_lift (hs c hc) (norm_pos_iff.mp ht) hw' hf
  have hj : (fun j => -Real.log ‖(logParam (t / c.a) ζ).1 (some j)‖) = radial ζ := by
    funext j
    simp [logParam, Complex.norm_exp, radial]
  rw [dyadicScale_logParam, hj]
  have h' := h t ht ht' c hc u hu (radial ζ)
  have h2 : (2 : ℝ) ^ c.p * r ≤ R := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) c.p) (hρ.le.trans hr)).trans h₀
  exact ⟨h' 2 (by constructor <;> norm_num) r ⟨hr, by linarith⟩
    (fun _ hz => annularScale_fits hR (by norm_num) hw (by linarith) (by linarith) h2 hz),
    h' 4 (by constructor <;> norm_num) (2 * r) ⟨by linarith, by linarith⟩
      (fun _ hz => annularScale_fits hR (by norm_num) hw (by linarith) h₁ h₀ hz)⟩

end UniformSkoda
