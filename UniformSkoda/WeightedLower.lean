module

public import UniformSkoda.Weighted
public import UniformSkoda.WeightedLowerGrid
import UniformSkoda.LogSimplex
import Mathlib.Tactic

/-!
# The denominator estimate on a maximal face

For the passage from §3.1 to (4), an upper bound alone on the normalizing
integral is insufficient. We prove a positive lower bound of order `T ^ m`
in a single chart containing `m + 1` zero-weight branches. The lattice
packing keeps all positively weighted depths bounded, including the
dependent depth when its weight is positive. No nonvanishing condition on
an integral is assumed.
-/

public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace UniformSkoda

variable {p q : ℕ}

/-- Each summation cell contains a ball of radius `1/4` in the product sup norm. -/
lemma scaleCell_volume_lower (q : ℕ) (k : Option (Fin p) → ℕ) :
    volume (ball (0 : LogSpace p q) (1/4)) ≤ volume (scaleCell q k) := by
  let : (volume : Measure (LogSpace p q)).IsAddHaarMeasure := logSpace_haar p q
  let c := shift q (fun i => gridCorner k i + 1/2)
  rw [← Measure.addHaar_ball_center volume c]
  apply measure_mono
  intro z hz
  rw [mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hz
  refine ⟨fun i => ?_, ?_⟩
  · have h := (norm_le_pi_norm (z - c).1 i).trans_lt hz.1
    have hre := (Complex.abs_re_le_norm _).trans_lt h
    have him := (Complex.abs_im_le_norm _).trans_lt h
    simp only [c, shift, Prod.fst_sub, Pi.sub_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero] at hre him
    obtain ⟨hl, hu⟩ := abs_lt.mp hre
    refine ⟨⟨?_, ?_⟩, by linarith [Real.two_le_pi]⟩ <;> unfold radial <;> linarith
  · simpa [c, shift] using hz.2.le

private lemma buffered_grid_cell {T : ℝ} (hT : 0 ≤ T)
    {k : Option (Fin p) → ℕ} (hsum : (∑ i, k i) = ⌊T⌋₊)
    (hb : ∀ i, 2 * p + 4 ≤ k i) (q : ℕ) :
    k ∈ scaleGrid p T ∧ scaleCell q k ⊆ innerBox p q T := by
  have hb' (i) : 2 * (p : ℝ) + 4 ≤ k i := by exact_mod_cast hb i
  constructor
  · refine mem_scaleGrid.mpr ⟨hsum, fun i => ?_⟩
    cases i with
    | some i =>
      change (p : ℝ) + 2 ≤ (k (some i) : ℝ)
      linarith [hb' (some i)]
    | none =>
      rw [Fintype.sum_option] at hsum
      have he : (k none : ℝ) + (∑ j, gridCorner k j) = (⌊T⌋₊ : ℝ) := by
        unfold gridCorner
        rw [← Nat.cast_sum, ← Nat.cast_add, hsum]
      rw [depth_none]
      linarith [hb' none, Nat.floor_le hT]
  · intro z hz
    exact ⟨fun i => by linarith [(scaleCell_depth hT hsum hz i).1, hb' i],
      fun j => (hz.1 j).2, hz.2⟩

private lemma buffered_grid_weight {T : ℝ} (hT : 0 ≤ T)
    {a : Option (Fin p) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {k : Option (Fin p) → ℕ} (hsum : (∑ i, k i) = ⌊T⌋₊)
    (hb : ∀ i, a i ≠ 0 → k i = 2 * p + 4)
    {z : LogSpace p q} (hz : z ∈ scaleCell q k) :
    ENNReal.ofReal (Real.exp (-(∑ i, 2 * a i * (2 * (p : ℝ) + 5)))) ≤ logWeight T a z := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  refine Finset.sum_le_sum (fun i _ => ?_)
  by_cases h : a i = 0
  · simp [h]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (ha i))
  have hu := (scaleCell_depth hT hsum hz i).2
  rw [hb i h] at hu
  push_cast at hu
  linarith

private lemma lower_grid_count {T : ℝ} (hT : 0 ≤ T) (m d : ℕ) (hd : 0 < d) :
    (T / d) ^ m ≤ (((⌊T⌋₊ / d + 1) ^ m : ℕ) : ℝ) := by
  rw [Nat.cast_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  apply (div_le_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ))).mpr
  have h : ⌊T⌋₊ + 1 ≤ (⌊T⌋₊ / d + 1) * d := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ hd
  have hc : (⌊T⌋₊ : ℝ) + 1 ≤ ((⌊T⌋₊ / d + 1 : ℕ) : ℝ) * d := by exact_mod_cast h
  exact (Nat.lt_floor_add_one T).le.trans hc

/-- The lower estimate needed to normalize the volume in Li, §3.1.
The chart has exactly `m+1` components of weight zero and may also contain
other components. The proof permits both depth zero and real weights. -/
theorem weighted_innerBox_lower (q m : ℕ) (a : Option (Fin p) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hm : (Finset.univ.filter (fun i => a i = 0)).card = m + 1) :
    ∃ T₀ c : ℝ, 0 < c ∧ ∀ T : ℝ, T₀ ≤ T →
      ENNReal.ofReal (c * T ^ m) ≤ ∫⁻ z in innerBox p q T, logWeight T a z := by
  let : (volume : Measure (LogSpace p q)).IsAddHaarMeasure := logSpace_haar p q
  let d := 2 * Fintype.card (Option (Fin p))
  have hd : 0 < d := by simp [d]
  let b := 2 * p + 4
  let V := volume (ball (0 : LogSpace p q) (1/4))
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  have hVpos : 0 < V.toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num : (0 : ℝ) < 1/4)).ne' hV
  let W := Real.exp (-(∑ i, 2 * a i * (2 * (p : ℝ) + 5)))
  have hW : 0 < W := Real.exp_pos _
  refine ⟨(d * b : ℕ), W * V.toReal / (d : ℝ) ^ m, by positivity, ?_⟩
  intro T hT
  have ht := (Nat.cast_nonneg _).trans hT
  obtain ⟨s, hcard, hs⟩ := weighted_grid_packing
    (Finset.univ.filter (fun i => a i = 0)) hm b ⌊T⌋₊ (Nat.le_floor hT)
  have hb (k) (hk : k ∈ s) :=
    buffered_grid_cell ht (hs k hk).1 (hs k hk).2.1 q
  have hdisj : (↑s : Set _).PairwiseDisjoint (scaleCell q) :=
    Set.Pairwise.mono (fun k hk => (hb k hk).1) (scaleGrid_disjoint p q T)
  have hsub : (⋃ k ∈ s, scaleCell q k) ⊆ innerBox p q T :=
    Set.iUnion₂_subset (fun k hk => (hb k hk).2)
  have hmass (k) (hk : k ∈ s) :
      ENNReal.ofReal (W * V.toReal) ≤ ∫⁻ z in scaleCell q k, logWeight T a z := by
    calc
      _ = ENNReal.ofReal W * V := by rw [ENNReal.ofReal_mul hW.le, ENNReal.ofReal_toReal hV]
      _ ≤ ∫⁻ _z in scaleCell q k, ENNReal.ofReal W := by
        rw [setLIntegral_const]
        exact mul_le_mul_right (scaleCell_volume_lower q k) _
      _ ≤ _ := setLIntegral_mono' (measurableSet_scaleCell q k) fun _ hz =>
        buffered_grid_weight ht ha (hs k hk).1
          (fun i hi => (hs k hk).2.2 i (by simp [hi])) hz
  have hcount : (T / d) ^ m ≤ (s.card : ℝ) := by
    rw [hcard]
    exact lower_grid_count ht m d hd
  calc
    _ = ENNReal.ofReal ((T / d) ^ m * (W * V.toReal)) := by
      rw [div_pow]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (s.card * (W * V.toReal)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcount (mul_pos hW hVpos).le)
    _ = ∑ _k ∈ s, ENNReal.ofReal (W * V.toReal) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ ∑ k ∈ s, ∫⁻ z in scaleCell q k, logWeight T a z := Finset.sum_le_sum hmass
    _ = ∫⁻ z in ⋃ k ∈ s, scaleCell q k, logWeight T a z :=
      (lintegral_biUnion_finset hdisj (fun k _ => measurableSet_scaleCell q k) _).symm
    _ ≤ _ := lintegral_mono_set hsub

end UniformSkoda
