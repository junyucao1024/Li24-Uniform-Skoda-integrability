module

public import UniformSkoda.LogDomain
public import UniformSkoda.WeightedGrid
public import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic

/-!
# The local summation in Theorem 2.9

In Li, §2.6, a priori the number of logarithmic scales can grow with the
parameter. We use a disjoint grid of half-open unit cells. Every cell sits
in a translated fixed box. Its last index records the difference between
the integer part of the total depth and the sum of the independent indices.
Rounding all the independent coordinates changes the dependent depth by
at most `p`. The discrete simplex estimate then gives the exact power of
the logarithm in (4).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace UniformSkoda

variable {p q : ℕ}

/-- Integer corners of the independent logarithmic coordinates. -/
@[expose] def gridCorner (k : Option (Fin p) → ℕ) : Fin p → ℝ := fun j => k (some j)

/-- Level `⌊T⌋₊` cells with enough space for the enlarged log boxes. -/
@[expose] def scaleGrid (p : ℕ) (T : ℝ) : Finset (Option (Fin p) → ℕ) :=
  (Fintype.piFinset (fun _ : Option (Fin p) => Finset.range (⌊T⌋₊ + 1))).filter
    fun k => (∑ i, k i) = ⌊T⌋₊ ∧ ∀ i, (p : ℝ) + 2 ≤ depth T (gridCorner k) i

/-- The half-open cells are used for summation, while local analytic
estimates can be proved on translated copies of the closed `logBox`. -/
@[expose] def scaleCell (q : ℕ) (k : Option (Fin p) → ℕ) : Set (LogSpace p q) :=
  {z | (∀ j, radial z j ∈ Set.Ico (gridCorner k j) (gridCorner k j + 1) ∧
    |(z.1 j).im| ≤ Real.pi) ∧ ‖z.2‖ ≤ 1/4}

lemma mem_scaleGrid {k : Option (Fin p) → ℕ} {T : ℝ} :
    k ∈ scaleGrid p T ↔
      (∑ i, k i) = ⌊T⌋₊ ∧ ∀ i, (p : ℝ) + 2 ≤ depth T (gridCorner k) i := by
  rw [scaleGrid, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨h, _⟩
  refine Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_))
  exact (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq h

lemma measurableSet_scaleCell (q : ℕ) (k : Option (Fin p) → ℕ) :
    MeasurableSet (scaleCell q k) := by
  rw [scaleCell, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter ?_) (measurableSet_le (by fun_prop)
    measurable_const)
  intro i
  rw [Set.ofPred_and]
  exact (measurableSet_Ico.preimage
    (show Measurable (fun z : LogSpace p q => radial z i) by unfold radial; fun_prop)).inter
      (measurableSet_le (by fun_prop) measurable_const)

lemma scaleCell_subset (q : ℕ) (k : Option (Fin p) → ℕ) :
    scaleCell q k ⊆ (fun z => shift q (gridCorner k) + z) '' logBox p q := by
  intro z hz
  refine ⟨z - shift q (gridCorner k), ⟨?_, ?_⟩, add_sub_cancel _ _⟩
  · intro j
    have h := hz.1 j
    simp only [shift, Prod.fst_sub, Pi.sub_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    refine ⟨abs_le.mpr ?_, h.2⟩
    have h₁ : gridCorner k j ≤ (z.1 j).re ∧ (z.1 j).re < gridCorner k j + 1 := h.1
    constructor <;> linarith
  · simpa [shift] using hz.2

lemma scaleGrid_disjoint (p q : ℕ) (T : ℝ) :
    (↑(scaleGrid p T) : Set _).PairwiseDisjoint (scaleCell (p := p) q) := by
  apply Set.pairwiseDisjoint_iff.mpr
  rintro k hk l hl ⟨z, hzk, hzl⟩
  have hi (i : Fin p) : k (some i) = l (some i) := by
    have h0 : 0 ≤ radial z i := (Nat.cast_nonneg _).trans (hzk.1 i).1.1
    exact ((Nat.floor_eq_iff h0).mpr (hzk.1 i).1).symm.trans
      ((Nat.floor_eq_iff h0).mpr (hzl.1 i).1)
  funext i
  cases i with
  | some i => exact hi i
  | none =>
    have ht := (mem_scaleGrid.mp hk).1.trans (mem_scaleGrid.mp hl).1.symm
    rw [Fintype.sum_option, Fintype.sum_option l] at ht
    simp_rw [hi] at ht
    exact Nat.add_right_cancel ht

/-- Every point of the inner chart has a grid box. This includes depth
zero, where the independent index type is empty. -/
theorem innerBox_subset_grid (p q : ℕ) (T : ℝ) :
    innerBox p q T ⊆ ⋃ k ∈ scaleGrid p T, scaleCell q k := by
  intro z hz
  let r := radial z
  let n (i : Fin p) := ⌊r i⌋₊
  have hnone : (p : ℝ) + 4 ≤ T - ∑ i, r i := hz.1 none
  have hsome (i : Fin p) : (p : ℝ) + 4 ≤ r i := hz.1 (some i)
  have hlo (i : Fin p) : (n i : ℝ) ≤ r i := Nat.floor_le (by linarith [hsome i])
  have hhi (i : Fin p) : r i < (n i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsum : ((∑ i, n i : ℕ) : ℝ) ≤ ∑ i, r i := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum (fun i _ => hlo i)
  have htotal : (∑ i, n i) ≤ ⌊T⌋₊ := Nat.le_floor (by linarith)
  let k : Option (Fin p) → ℕ := fun i => i.elim (⌊T⌋₊ - ∑ j, n j) n
  refine Set.mem_iUnion₂.mpr ⟨k, mem_scaleGrid.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [Fintype.sum_option]
    exact Nat.sub_add_cancel htotal
  · intro i
    cases i with
    | none =>
      change (p : ℝ) + 2 ≤ T - ∑ i, (n i : ℝ)
      rw [← Nat.cast_sum]
      linarith
    | some i =>
      change (p : ℝ) + 2 ≤ (n i : ℝ)
      linarith [hhi i, hsome i]
  · exact ⟨fun i => ⟨⟨hlo i, hhi i⟩, hz.2.1 i⟩, hz.2.2⟩

/-- Simultaneous rounding changes a cell's dependent depth by at most
`p` downwards and by at most one upwards. -/
lemma scaleCell_depth {T : ℝ} (hT : 0 ≤ T) {k : Option (Fin p) → ℕ}
    (hk : (∑ i, k i) = ⌊T⌋₊) {z : LogSpace p q} (hz : z ∈ scaleCell q k)
    (i : Option (Fin p)) :
    (k i : ℝ) - p ≤ depth T (radial z) i ∧ depth T (radial z) i ≤ (k i : ℝ) + 1 := by
  cases i with
  | some j =>
    exact ⟨(sub_le_self _ (Nat.cast_nonneg p)).trans (hz.1 j).1.1, (hz.1 j).1.2.le⟩
  | none =>
    rw [Fintype.sum_option] at hk
    have he : (k none : ℝ) + (∑ j, gridCorner k j) = (⌊T⌋₊ : ℝ) := by
      unfold gridCorner
      rw [← Nat.cast_sum, ← Nat.cast_add, hk]
    have hsum : ∑ j, radial z j ≤ ∑ j, (gridCorner k j + 1) :=
      Finset.sum_le_sum (fun j _ => (hz.1 j).1.2.le)
    have hlo : ∑ j, gridCorner k j ≤ ∑ j, radial z j :=
      Finset.sum_le_sum (fun j _ => (hz.1 j).1.1)
    rw [Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hsum
    rw [depth]
    constructor
    · linarith [Nat.floor_le hT]
    · linarith [Nat.lt_floor_add_one T]

/-- The loss in the monomial from rounding is at most
`exp (2 * a none * p)`. All independent coordinates become smaller on
rounding, so only the dependent weight enters this factor. -/
lemma logWeight_le_grid {T : ℝ} (hT : 0 ≤ T) {a : Option (Fin p) → ℝ}
    (ha : ∀ i, 0 ≤ a i) {k : Option (Fin p) → ℕ} (hk : k ∈ scaleGrid p T)
    {z : LogSpace p q} (hz : z ∈ scaleCell q k) :
    logWeight T a z ≤ ENNReal.ofReal (Real.exp (2 * a none * p) *
      Real.exp (-(∑ i, 2 * a i * k i))) := by
  have h0 := (scaleCell_depth hT (mem_scaleGrid.mp hk).1 hz none).1
  have hm := mul_le_mul_of_nonneg_left h0 (mul_nonneg zero_le_two (ha none))
  have hi : ∑ j, 2 * a (some j) * (k (some j) : ℝ) ≤
      ∑ j, 2 * a (some j) * depth T (radial z) (some j) :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hz.1 j).1.1
      (mul_nonneg zero_le_two (ha _)))
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_add, Real.exp_le_exp, Fintype.sum_option, Fintype.sum_option
    (fun i => 2 * a i * (k i : ℝ))]
  linarith

/-- Li, §2.6, local summation with the full normalization of (4). The
constant is chosen before the parameter and the integrand, which can be
infinite at poles. Neither a probability measure nor integral orders of
vanishing are needed. -/
theorem weighted_innerBox (q m : ℕ) (a : Option (Fin p) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hm : (Finset.univ.filter (fun i => a i = 0)).card ≤ m + 1)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ f : LogSpace p q → ℝ≥0∞,
      (∀ r : Fin p → ℝ, (∀ i, (p : ℝ) + 2 ≤ depth T r i) →
        (∫⁻ z in logBox p q, f (shift q r + z)) ≤ ENNReal.ofReal A) →
      (∫⁻ z in innerBox p q T, logWeight T a z * f z) ≤ ENNReal.ofReal (C * T ^ m) := by
  obtain ⟨B, hB, hsum⟩ := weighted_level_sum a ha hm
  let D := Real.exp (2 * a none * p)
  have hD : 0 < D := Real.exp_pos _
  refine ⟨D * B * 2 ^ m * A, by positivity, ?_⟩
  intro T hT f hf
  let w (k : Option (Fin p) → ℕ) := Real.exp (-(∑ i, 2 * a i * k i))
  have hw (k : Option (Fin p) → ℕ) : 0 < w k := Real.exp_pos _
  have ht : 0 ≤ T := by linarith
  let : (volume : Measure (LogSpace p q)).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := volume) (ν := volume)
  have hlocal (k : Option (Fin p) → ℕ) (hk : k ∈ scaleGrid p T) :
      (∫⁻ z in scaleCell q k, logWeight T a z * f z) ≤ ENNReal.ofReal (D * w k * A) := by
    have hshift := hf (gridCorner k) (mem_scaleGrid.mp hk).2
    rw [(measurePreserving_add_left volume _).setLIntegral_comp_emb
      (measurableEmbedding_addLeft _) f] at hshift
    calc
      _ ≤ ∫⁻ z in scaleCell q k, ENNReal.ofReal (D * w k) * f z :=
        setLIntegral_mono' (measurableSet_scaleCell q k) fun _ hz =>
          mul_le_mul_left (logWeight_le_grid ht ha hk hz) _
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_mul' hA.le]
        exact mul_le_mul_right ((lintegral_mono_set (scaleCell_subset q k)).trans hshift) _
  have hgrid : (∑ k ∈ scaleGrid p T, w k) ≤ B * (2 * T) ^ m := by
    apply (hsum ⌊T⌋₊ (scaleGrid p T) fun _ hk => (mem_scaleGrid.mp hk).1).trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le ht]) _
  calc
    _ ≤ ∫⁻ z in ⋃ k ∈ scaleGrid p T, scaleCell q k, logWeight T a z * f z :=
      lintegral_mono_set (innerBox_subset_grid p q T)
    _ = ∑ k ∈ scaleGrid p T, ∫⁻ z in scaleCell q k, logWeight T a z * f z :=
      lintegral_biUnion_finset (scaleGrid_disjoint p q T)
        (fun k _ => measurableSet_scaleCell q k) _
    _ ≤ ∑ k ∈ scaleGrid p T, ENNReal.ofReal (D * w k * A) :=
      Finset.sum_le_sum hlocal
    _ = ENNReal.ofReal (D * (∑ k ∈ scaleGrid p T, w k) * A) := by
      rw [Finset.mul_sum, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
      exact fun k _ => (mul_pos (mul_pos hD (hw k)) hA).le
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrid hD.le) hA.le).trans
      rw [mul_pow]
      exact le_of_eq (by ring)

end UniformSkoda
