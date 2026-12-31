module

public import UniformSkoda.ScaleAverageMargin

/-!
# Summing the weighted scales on arbitrary compact chart regions

Li, §2.6, equation (4). We let a half-open grid extend all the way
to the faces of the simplex and intersect its cells with the given
chart margin. The logarithmic estimates on these intersections only
need upper bounds, so no lower bound on their volumes is imposed.
The grid records the dependent coordinate as well, preserving the
power of the logarithm for every ordering of the real weights.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

variable {p q : ℕ} {T ε ρ : ℝ}

/-- The principal logarithmic part of a compact polydisc in the chart. -/
@[expose] def marginBox (p q : ℕ) (T ε ρ : ℝ) : Set (LogSpace p q) :=
  {z | (∀ j, ε ≤ depth T (radial z) j) ∧ (∀ j, |(z.1 j).im| ≤ Real.pi) ∧ ‖z.2‖ ≤ ρ}

namespace Margin

private def grid (p : ℕ) (T : ℝ) : Finset (Option (Fin p) → ℕ) :=
  (Fintype.piFinset (fun _ : Option (Fin p) => Finset.range (⌊T⌋₊ + 1))).filter
    fun k => (∑ i, k i) = ⌊T⌋₊

private theorem mem_grid {k : Option (Fin p) → ℕ} :
    k ∈ grid p T ↔ (∑ i, k i) = ⌊T⌋₊ := by
  rw [grid, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  refine Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_))
  exact (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq h

private def cell (q : ℕ) (T ε ρ : ℝ) (k : Option (Fin p) → ℕ) : Set (LogSpace p q) :=
  {z | (z.1, (0 : Fin q → ℂ)) ∈ scaleCell q k ∧
    (∀ j, ε ≤ depth T (radial z) j) ∧ ‖z.2‖ ≤ ρ}

private theorem measurableSet_cell (q : ℕ) (T ε ρ : ℝ) (k : Option (Fin p) → ℕ) :
    MeasurableSet (cell q T ε ρ k) := by
  rw [cell, Set.ofPred_and, Set.ofPred_and, Set.ofPred_forall]
  refine ((measurableSet_scaleCell q k).preimage
    (show Measurable (fun z : LogSpace p q => (z.1, (0 : Fin q → ℂ))) by fun_prop)).inter
    ((MeasurableSet.iInter fun j => measurableSet_le measurable_const ?_).inter
      (measurableSet_le (by fun_prop) measurable_const))
  cases j <;> simp only [depth_none, depth_some, radial] <;> fun_prop

private theorem disjoint (p q : ℕ) (T ε ρ : ℝ) :
    (↑(grid p T) : Set _).PairwiseDisjoint (cell (p := p) q T ε ρ) := by
  apply Set.pairwiseDisjoint_iff.mpr
  rintro k hk l hl ⟨z, hzk, hzl⟩
  have hi (i : Fin p) : k (some i) = l (some i) := by
    have h0 : 0 ≤ radial z i := (Nat.cast_nonneg _).trans (hzk.1.1 i).1.1
    exact ((Nat.floor_eq_iff h0).mpr (hzk.1.1 i).1).symm.trans
      ((Nat.floor_eq_iff h0).mpr (hzl.1.1 i).1)
  funext i
  cases i with
  | some i => exact hi i
  | none =>
    have ht := (mem_grid.mp hk).trans (mem_grid.mp hl).symm
    rw [Fintype.sum_option, Fintype.sum_option l] at ht
    simp_rw [hi] at ht
    exact Nat.add_right_cancel ht

private theorem cover (p q : ℕ) (T ρ : ℝ) (hε : 0 ≤ ε) :
    marginBox p q T ε ρ ⊆ ⋃ k ∈ grid p T, cell q T ε ρ k := by
  intro z hz
  let r := radial z
  let n (i : Fin p) := ⌊r i⌋₊
  have hnone : ε ≤ T - ∑ i, r i := hz.1 none
  have hsome (i : Fin p) : ε ≤ r i := hz.1 (some i)
  have hlo (i : Fin p) : (n i : ℝ) ≤ r i := Nat.floor_le (hε.trans (hsome i))
  have hhi (i : Fin p) : r i < (n i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsum : ((∑ i, n i : ℕ) : ℝ) ≤ ∑ i, r i := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum (fun i _ => hlo i)
  have htotal : (∑ i, n i) ≤ ⌊T⌋₊ := Nat.le_floor (by linarith)
  let k : Option (Fin p) → ℕ := fun i => i.elim (⌊T⌋₊ - ∑ j, n j) n
  refine Set.mem_iUnion₂.mpr ⟨k, mem_grid.mpr ?_, ?_⟩
  · rw [Fintype.sum_option]
    exact Nat.sub_add_cancel htotal
  · exact ⟨⟨fun i => ⟨⟨hlo i, hhi i⟩, hz.2.1 i⟩, by simp⟩, hz.1, hz.2.2⟩

private theorem corner (hT : 0 ≤ T) {k : Option (Fin p) → ℕ} (hk : k ∈ grid p T)
    (i : Option (Fin p)) :
    (k i : ℝ) ≤ depth T (gridCorner k) i ∧ depth T (gridCorner k) i ≤ (k i : ℝ) + 1 := by
  cases i with
  | some j => exact ⟨le_rfl, (lt_add_one _).le⟩
  | none =>
    have he := mem_grid.mp hk
    rw [Fintype.sum_option] at he
    have h : (k none : ℝ) + (∑ j, gridCorner k j) = (⌊T⌋₊ : ℝ) := by
      unfold gridCorner
      rw [← Nat.cast_sum, ← Nat.cast_add, he]
    rw [depth_none]
    constructor <;> linarith [Nat.floor_le hT, Nat.lt_floor_add_one T]

private theorem cell_subset (q : ℕ) (ε ρ : ℝ) (hT : 0 ≤ T)
    {k : Option (Fin p) → ℕ} (hk : k ∈ grid p T) :
    cell q T ε ρ k ⊆ marginScale q T ε ρ (p + 1 : ℝ) (gridCorner k) := by
  intro z hz
  refine ⟨fun i => ⟨hz.2.1 i, abs_le.mpr ?_⟩, fun j => (hz.1.1 j).2, hz.2.2⟩
  have h : (k i : ℝ) - p ≤ depth T (radial z) i ∧ depth T (radial z) i ≤ (k i : ℝ) + 1 :=
    scaleCell_depth hT (mem_grid.mp hk) hz.1 i
  constructor <;> linarith [(corner hT hk i).1, (corner hT hk i).2, Nat.cast_nonneg (α := ℝ) p]

private theorem weight_le (hT : 0 ≤ T) {a : Option (Fin p) → ℝ}
    (ha : ∀ i, 0 ≤ a i) {k : Option (Fin p) → ℕ} (hk : k ∈ grid p T)
    {z : LogSpace p q} (hz : z ∈ cell q T ε ρ k) :
    logWeight T a z ≤ ENNReal.ofReal (Real.exp (2 * a none * p) *
      Real.exp (-(∑ i, 2 * a i * k i))) := by
  have h0 : (k none : ℝ) - p ≤ depth T (radial z) none :=
    (scaleCell_depth hT (mem_grid.mp hk) hz.1 none).1
  have hm := mul_le_mul_of_nonneg_left h0 (mul_nonneg zero_le_two (ha none))
  have hi : ∑ j, 2 * a (some j) * (k (some j) : ℝ) ≤
      ∑ j, 2 * a (some j) * depth T (radial z) (some j) :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hz.1.1 j).1.1
      (mul_nonneg zero_le_two (ha _)))
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_add, Real.exp_le_exp, Fintype.sum_option, Fintype.sum_option
    (fun i => 2 * a i * (k i : ℝ))]
  linarith

end Margin

open Margin in
/-- Local weighted summation for a fixed positive margin. The power of
the log length is determined by the zero weights, including the dependent
coordinate. The choice of margin does not enter the grid constant. -/
theorem weighted_marginBox (q m : ℕ) (a : Option (Fin p) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hm : (Finset.univ.filter (fun i => a i = 0)).card ≤ m + 1)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ ε : ℝ, 0 ≤ ε → ∀ ρ : ℝ,
      ∀ f : LogSpace p q → ℝ≥0∞,
      (∀ r, (∀ i, 0 ≤ depth T r i) →
        (∫⁻ z in marginScale q T ε ρ (p + 1 : ℝ) r, f z) ≤ ENNReal.ofReal A) →
      (∫⁻ z in marginBox p q T ε ρ, logWeight T a z * f z) ≤ ENNReal.ofReal (C * T ^ m) := by
  obtain ⟨B, hB, hsum⟩ := weighted_level_sum a ha hm
  let D := Real.exp (2 * a none * p)
  have hD : 0 < D := Real.exp_pos _
  refine ⟨D * B * 2 ^ m * A, by positivity, ?_⟩
  intro T hT ε hε ρ f hf
  let w (k : Option (Fin p) → ℕ) := Real.exp (-(∑ i, 2 * a i * k i))
  have hw (k : Option (Fin p) → ℕ) : 0 < w k := Real.exp_pos _
  have ht : 0 ≤ T := by linarith
  have hlocal (k : Option (Fin p) → ℕ) (hk : k ∈ grid p T) :
      (∫⁻ z in cell q T ε ρ k, logWeight T a z * f z) ≤ ENNReal.ofReal (D * w k * A) := by
    have hshift := hf (gridCorner k) fun i => (Nat.cast_nonneg _).trans (corner ht hk i).1
    calc
      _ ≤ ∫⁻ z in cell q T ε ρ k, ENNReal.ofReal (D * w k) * f z :=
        setLIntegral_mono' (measurableSet_cell q T ε ρ k) fun _ hz =>
          mul_le_mul_left (weight_le ht ha hk hz) _
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul' hA.le]
        exact mul_le_mul_right ((lintegral_mono_set (cell_subset q ε ρ ht hk)).trans hshift) _
  have hgrid : (∑ k ∈ grid p T, w k) ≤ B * (2 * T) ^ m := by
    apply (hsum ⌊T⌋₊ (grid p T) fun _ hk => mem_grid.mp hk).trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le ht]) _
  calc
    _ ≤ ∫⁻ z in ⋃ k ∈ grid p T, cell q T ε ρ k, logWeight T a z * f z :=
      lintegral_mono_set (cover p q T ρ hε)
    _ = ∑ k ∈ grid p T, ∫⁻ z in cell q T ε ρ k, logWeight T a z * f z :=
      lintegral_biUnion_finset (disjoint p q T ε ρ)
        (fun k _ => measurableSet_cell q T ε ρ k) _
    _ ≤ ∑ k ∈ grid p T, ENNReal.ofReal (D * w k * A) :=
      Finset.sum_le_sum hlocal
    _ = ENNReal.ofReal (D * (∑ k ∈ grid p T, w k) * A) := by
      rw [Finset.mul_sum, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
      exact fun k _ => (mul_pos (mul_pos hD (hw k)) hA).le
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrid hD.le) hA.le).trans
      rw [mul_pow]
      exact le_of_eq (by ring)

/-- The independent coordinate polydisc with all branch coordinates
nonzero and the dependent coordinate included in the norm bound. -/
@[expose] def cartesianMargin (p q : ℕ) (s : ℂ) (R : ℝ) : Set (LogSpace p q) :=
  {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre s z‖ ≤ R}

theorem measurableSet_cartesianMargin (p q : ℕ) (s : ℂ) (R : ℝ) :
    MeasurableSet (cartesianMargin p q s R) := by
  have hm : Measurable (cartesianFibre (p := p) (q := q) s) := by
    unfold cartesianFibre
    refine Measurable.prodMk (measurable_pi_iff.mpr ?_) measurable_snd
    rintro (_ | j) <;> dsimp <;> fun_prop
  rw [cartesianMargin, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun j => (measurableSet_eq_fun (by fun_prop) measurable_const).compl).inter
    (measurableSet_le hm.norm measurable_const)

theorem preimage_cartesianMargin_inter_angularBox (p q : ℕ) {s : ℂ} (hs : s ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    polarProjection ⁻¹' cartesianMargin p q s R ∩ angularBox p q =
      marginBox p q (logLength s) (-Real.log R) R := by
  ext ζ
  have hz (j : Fin p) : (polarProjection ζ).1 j ≠ 0 := Complex.exp_ne_zero _
  have he (j : Option (Fin p)) :
      ‖(logParam s ζ).1 j‖ ≤ R ↔ -Real.log R ≤ depth (logLength s) (radial ζ) j := by
    rw [norm_logParam hs, ← Real.le_log_iff_exp_le hR]
    constructor <;> intro h <;> linarith
  simp only [mem_inter_iff, mem_preimage, cartesianMargin, angularBox, marginBox, mem_ofPred_eq,
    cartesianFibre_polarProjection, Prod.norm_def, max_le_iff,
    pi_norm_le_iff_of_nonneg hR.le, he]
  rw [and_iff_right hz]
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

/-- Polar substitution with an arbitrary fixed radius and real weights. -/
theorem lintegral_marginBox {s : ℂ} (hs : s ≠ 0) {R : ℝ} (hR : 0 < R)
    (a : Option (Fin p) → ℝ) (f : Ambient p q → ℝ≥0∞) :
    (∫⁻ ζ in marginBox p q (logLength s) (-Real.log R) R,
      logWeight (logLength s) a ζ * f (logParam s ζ)) =
    ∫⁻ z in cartesianMargin p q s R, independentWeight s a z * polarDensity z *
      f (cartesianFibre s z) := by
  rw [← preimage_cartesianMargin_inter_angularBox p q hs hR]
  simp_rw [logLength, ← independentWeight_polarProjection hs, ← cartesianFibre_polarProjection]
  rw [lintegral_polarProjection_restrict (measurableSet_cartesianMargin p q s R)
      (fun z => independentWeight s a z * f (cartesianFibre s z))]
  exact lintegral_congr fun _ => by ac_rfl

end UniformSkoda
