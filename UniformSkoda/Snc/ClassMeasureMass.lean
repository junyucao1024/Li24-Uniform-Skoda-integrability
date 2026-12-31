module

public import UniformSkoda.Snc.ClassMeasureLog
import UniformSkoda.ScaleAverageGrid

/-!
# Total mass under Li §2.6, (4)

This is the normalization claim immediately following (4) and preceding
Theorem 2.9. A bounded logarithmic scale has bounded volume. Summing
the monomial weights over a grid in the full unit polydisc gives the
power of the base logarithm. A finite cover therefore bounds the mass
of the entire fibre. No potential or local Skoda inequality is used.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

variable {p : ℕ}

private theorem unit_marginScale_subset (q : ℕ) (T : ℝ) (r : Fin p → ℝ) :
    marginScale q T 0 1 (p + 1 : ℝ) r ⊆ ball (shift q r) ((p : ℝ) + 2 + Real.pi) := by
  intro z hz
  rw [mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
  constructor
  · have hle : ‖(z - shift q r).1‖ ≤ (p : ℝ) + 1 + Real.pi := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro j
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [shift, Prod.fst_sub, Pi.sub_apply, Complex.sub_re, Complex.ofReal_re,
        Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact add_le_add (hz.1 (some j)).2 (hz.2.1 j)
    linarith
  · simpa [shift] using hz.2.2.trans_lt
      (by linarith [Nat.cast_nonneg (α := ℝ) p, Real.pi_pos] : (1 : ℝ) < p + 2 + Real.pi)

/-- The logarithmic mass with monomial weight on the whole closed unit
polydisc. Bounding this larger region removes dependence on the radii. -/
theorem weighted_cartesian_unit_mass (q m : ℕ) (a : Option (Fin p) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hm : (Finset.univ.filter (fun i => a i = 0)).card ≤ m + 1)
    {b : ℂ} (hb : b ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      (∫⁻ z in cartesianMargin p q (t / b) 1, independentWeight (t / b) a z * polarDensity z)
        ≤ ENNReal.ofReal (C * logLength t ^ m) := by
  let := logSpace_haar p q
  let V := volume (ball (0 : LogSpace p q) ((p : ℝ) + 2 + Real.pi))
  have hf : V ≠ ⊤ := measure_ball_lt_top.ne
  have hv : V ≤ ENNReal.ofReal (V.toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hf]
    exact le_add_of_nonneg_right bot_le
  obtain ⟨C, hC, h⟩ := weighted_marginBox q m a ha hm (V.toReal + 1) (by positivity)
  refine ⟨C * 2 ^ m, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_logLength.eventually
    (eventually_ge_atTop (|Real.log ‖b‖| + 1))] with t ht hL
  have hT : 1 ≤ logLength (t / b) := by
    rw [logLength_div ht hb]
    linarith [neg_le_abs (Real.log ‖b‖)]
  have hT' : logLength (t / b) ≤ 2 * logLength t := by
    rw [logLength_div ht hb]
    linarith [le_abs_self (Real.log ‖b‖)]
  have hu (r : Fin p → ℝ) (_ : ∀ i, 0 ≤ depth (logLength (t / b)) r i) :
      (∫⁻ _z in marginScale q (logLength (t / b)) 0 1 (p + 1 : ℝ) r, (1 : ℝ≥0∞)) ≤
        ENNReal.ofReal (V.toReal + 1) := by
    rw [setLIntegral_one]
    apply (measure_mono (unit_marginScale_subset q _ r)).trans
    rw [Measure.addHaar_ball_center volume (shift q r)]
    exact hv
  have he := lintegral_marginBox (p := p) (q := q) (div_ne_zero ht hb)
    (show (0 : ℝ) < 1 from zero_lt_one) a (fun _ => 1)
  simp only [Real.log_one, neg_zero, mul_one] at he
  rw [← he]
  have hlocal := h _ hT 0 le_rfl 1 (fun _ => 1) hu
  simp only [mul_one] at hlocal
  apply hlocal.trans
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hT) hT' m) hC.le).trans
  rw [mul_pow, mul_assoc]

namespace Snc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] {d : ℕ}

namespace Family.Polydisc

variable {S : Family E X I d} (P : S.Polydisc) (ρ : Finset I → ℝ) (a : I → ℝ)

/-- The zero-weight labels of this chart meet at its centre. -/
theorem class_zero_count_le :
    (Finset.univ.filter fun j => (a ∘ P.label) j = 0).card ≤ S.exponent a + 1 := by
  classical
  let J := Finset.univ.filter fun j => (a ∘ P.label) j = 0
  change J.card ≤ _
  by_cases hJ : J.Nonempty
  · have h : (J.map P.label).card - 1 ≤ S.exponent a := by
      unfold Family.exponent
      refine Finset.le_sup (f := fun K : Finset I => K.card - 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hJ.map, ⟨P.map 0, ?_⟩, ?_⟩)
      · intro i hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
        exact (P.branches 0 (mem_closedBall_self zero_le_one) _).mpr ⟨j, rfl, rfl⟩
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact (Finset.mem_filter.mp hj).2
    rw [Finset.card_map] at h
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, Finset.card_empty]
    exact Nat.zero_le _

variable [MeasurableSpace X] [BorelSpace X]

/-- The chart's comparison measure has mass of order at most the
normalizing power of the logarithm, uniformly over all tubular radii. -/
theorem classMeasure_mass (ha : ∀ i, 0 ≤ a i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ ρ : Finset I → ℝ,
      P.classMeasure ρ a t univ ≤ ENNReal.ofReal (C * logLength t ^ S.exponent a) := by
  obtain ⟨C, hC, h⟩ := weighted_cartesian_unit_mass P.q (S.exponent a) (a ∘ P.label)
    (fun _ => ha _) (P.class_zero_count_le a) P.a_ne
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with t ht
  intro ρ
  have he := P.lintegral_classMeasure ρ a t (fun _ => 1) measurable_const
  simp only [lintegral_one, mul_one] at he
  rw [he]
  have hsub : P.classDomain ρ t ⊆ cartesianMargin P.p P.q (t / P.a) 1 :=
    fun _ hz => ⟨hz.1, hz.2.1.le.trans (by norm_num)⟩
  exact (lintegral_mono_set hsub).trans ht

/-- A local bound of class (4) gives bounded mass on this piece. -/
theorem mass_bound_piece (ha : ∀ i, 0 ≤ a i) (μ : ℂ → Measure X)
    (hμ : P.StratumBound ρ a μ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      μ t (S.fibre t ∩ P.piece ρ) ≤ ENNReal.ofReal A := by
  obtain ⟨B, hB, hb⟩ := P.classMeasure_mass a ha
  obtain ⟨C, hC, hc⟩ := (P.stratumBound_iff_measure ρ a μ).mp hμ
  refine ⟨C * B, by positivity, ?_⟩
  filter_upwards [hb, hc, tendsto_logLength.eventually (eventually_gt_atTop 0)] with t ht h hL
  have hu := h univ
  rw [Measure.restrict_apply_univ, smul_apply, smul_eq_mul] at hu
  apply (hu.trans (mul_le_mul_right (ht ρ) _)).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))

end Family.Polydisc

variable [MeasurableSpace X] [BorelSpace X]
    (S : Family E X I d) (ρ : Finset I → ℝ) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (μ : ℂ → Measure X) (s : Finset S.Polydisc)

include ha in
private theorem mass_bound_union (hμ : ∀ P ∈ s, P.StratumBound ρ a μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      μ t (S.fibre t ∩ ⋃ P ∈ s, P.piece ρ) ≤ ENNReal.ofReal C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, .of_forall fun _ => by simp⟩
  | @insert P s _ ih =>
    rw [Finset.forall_mem_insert] at hμ
    obtain ⟨A, hA, h⟩ := P.mass_bound_piece ρ a ha μ hμ.1
    obtain ⟨B, hB, h'⟩ := ih hμ.2
    refine ⟨A + B, add_pos hA hB, ?_⟩
    filter_upwards [h, h'] with t ht ht'
    rw [Finset.set_biUnion_insert, inter_union_distrib_left, ENNReal.ofReal_add hA.le hB.le]
    exact (measure_union_le _ _).trans (add_le_add ht ht')

include ha in
/-- Li §2.6, immediately after (4). The mass of the whole fibre is
uniformly bounded. A fixed finite cover suffices, and the proof does
not require a normalized potential on any of these fibres. -/
theorem mass_bound_of_strata
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ)
    (hμ : ∀ P ∈ s, P.StratumBound ρ a μ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      μ t (S.fibre t) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := mass_bound_union S ρ a ha μ s hμ
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (h.and hcov))
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro t hpos ht
  obtain ⟨hb, hsub⟩ := hd (y := t) (by rwa [dist_zero_right]) (norm_pos_iff.mp hpos)
  exact (measure_mono (subset_inter (Subset.refl _) hsub)).trans hb

include ha in
/-- The mass conclusion directly from domination of measures in (4). -/
theorem mass_bound_of_strata_measure
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ)
    (hμ : ∀ P ∈ s, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        (μ t).restrict (S.fibre t ∩ P.piece ρ) ≤
          ENNReal.ofReal (C / logLength t ^ S.exponent a) • P.classMeasure ρ a t) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      μ t (S.fibre t) ≤ ENNReal.ofReal C :=
  mass_bound_of_strata S ρ a ha μ s hcov fun P hP =>
    (P.stratumBound_iff_measure ρ a μ).mpr (hμ P hP)

include ha in
/-- With measures given intrinsically on each fibre, the mass on
the left is exactly the total mass of that measure. -/
theorem mass_bound_on_fibres (ν : ∀ t : ℂ, Measure (S.fibre t))
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ P ∈ s, P.piece ρ)
    (hν : ∀ P ∈ s, P.StratumBound ρ a (fun t => (ν t).map Subtype.val)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ν t univ ≤ ENNReal.ofReal C := by
  obtain ⟨δ, C, hδ, hC, h⟩ := mass_bound_of_strata S ρ a ha _ s hcov hν
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro t hpos ht
  have he : MeasurableSet (S.fibre t) := S.continuous.measurable (measurableSet_singleton _)
  have h' := h t hpos ht
  rw [Measure.map_apply measurable_subtypeVal he,
    show Subtype.val ⁻¹' S.fibre t = (univ : Set (S.fibre t)) from
      eq_univ_of_forall (fun z => z.property)] at h'
  exact h'

end Snc
end UniformSkoda
