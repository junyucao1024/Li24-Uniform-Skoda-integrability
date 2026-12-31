module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Summing monomials on discrete simplices

Li, §2.6, formula (4). The unknown constant in the mass bound depends on
the weights, but the degree of growth is only the number of zero weights
minus one (or zero if there are no zero weights). To see the loss of one
power directly, we project the lattice simplex away from a zero-weight
coordinate. This works even if the eliminated fibre coordinate has strictly
positive weight. Nothing here requires integral weights.
-/

public section

noncomputable section

open Finset

namespace UniformSkoda

private def geomFactor (a : ℝ) : ℝ :=
  if a = 0 then 1 else (1 - Real.exp (-(2 * a)))⁻¹

private lemma geomFactor_pos {a : ℝ} (ha : 0 ≤ a) : 0 < geomFactor a := by
  unfold geomFactor
  split
  · exact one_pos
  · rename_i hne
    exact inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
      linarith [lt_of_le_of_ne ha (Ne.symm hne)])))

private lemma weighted_line_sum {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    (∑ k ∈ range (N + 1), Real.exp (-(2 * a * k))) ≤
      geomFactor a * (if a = 0 then (N : ℝ) + 1 else 1) := by
  by_cases hz : a = 0
  · simp [hz, geomFactor]
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
  let b := Real.exp (-(2 * a))
  have hb : 0 < 1 - b := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have he (k : ℕ) : Real.exp (-(2 * a * k)) = b ^ k := by
    rw [show -(2 * a * k) = (k : ℝ) * (-(2 * a)) by ring, Real.exp_natCast_mul]
  simp only [he, geomFactor, ite_eq_right hz, mul_one, ← one_div]
  apply (le_div_iff₀ hb).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg (Real.exp_pos _).le _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exists_drop_coord [Nonempty ι] (a : ι → ℝ) {m : ℕ}
    (hm : (univ.filter (fun i => a i = 0)).card ≤ m + 1) :
    ∃ j, ((univ.filter (fun i => a i = 0)).erase j).card ≤ m := by
  by_cases h : (univ.filter (fun i => a i = 0)).Nonempty
  · obtain ⟨j, hj⟩ := h
    exact ⟨j, by rw [card_erase_of_mem hj]; omega⟩
  · obtain ⟨j⟩ := ‹Nonempty ι›
    exact ⟨j, by simp [not_nonempty_iff_eq_empty.mp h]⟩

private lemma grid_projection_inj {N : ℕ} {s : Finset (ι → ℕ)}
    (hs : ∀ k ∈ s, ∑ i, k i = N) (j : ι) :
    Set.InjOn (fun k : ι → ℕ => Function.update k j 0) s := by
  intro x hx y hy he
  have ho (i : ι) (hi : i ≠ j) : x i = y i := by
    simpa only [Function.update_of_ne hi] using congrFun he i
  have hσ : ∑ i ∈ univ.erase j, x i = ∑ i ∈ univ.erase j, y i :=
    sum_congr rfl (fun i hi => ho i (mem_erase.mp hi).1)
  have htotal := (hs x hx).trans (hs y hy).symm
  rw [← add_sum_erase _ x (mem_univ j), ← add_sum_erase _ y (mem_univ j), hσ] at htotal
  funext i
  by_cases hi : i = j
  · subst i
    exact Nat.add_right_cancel htotal
  exact ho i hi

private lemma weighted_grid_projection (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    {N : ℕ} {s : Finset (ι → ℕ)} (hs : ∀ k ∈ s, ∑ i, k i = N) (j : ι) :
    (∑ k ∈ s, Real.exp (-(∑ i, 2 * a i * k i))) ≤
      ∏ i, ∑ b ∈ range ((if i = j then 0 else N) + 1), Real.exp (-(2 * a i * b)) := by
  let proj := fun k : ι → ℕ => Function.update k j 0
  let r : ι → Finset ℕ := fun i => range ((if i = j then 0 else N) + 1)
  let w (i : ι) (k : ℕ) := Real.exp (-(2 * a i * k))
  have hsub : s.image proj ⊆ Fintype.piFinset r := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    refine Fintype.mem_piFinset.mpr ?_
    intro i
    by_cases hi : i = j
    · simp [r, proj, hi]
    have hki : k i ≤ N := (single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans_eq (hs k hk)
    simpa [r, proj, hi] using hki
  change _ ≤ ∏ i, ∑ b ∈ r i, w i b
  rw [prod_univ_sum r w]
  calc
    _ ≤ ∑ k ∈ s.image proj, ∏ i, w i (k i) := by
      rw [sum_image (grid_projection_inj hs j)]
      apply sum_le_sum
      intro k _
      rw [← sum_neg_distrib, Real.exp_sum]
      refine prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) ?_
      intro i _
      by_cases hi : i = j
      · simp only [hi, Function.update_self, w, Nat.cast_zero, mul_zero, neg_zero,
          Real.exp_zero]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg (mul_nonneg (by norm_num) (ha j)) (Nat.cast_nonneg _)))
      · simp [w, hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
      prod_nonneg fun _ _ => (Real.exp_pos _).le

/-- The discrete mass estimate for §2.6. The bound also holds for an
arbitrary subset of the lattice simplex of level `N`. Uniformity is in
the lattice level and the subset, with no restriction on the ordering of
the nonnegative real weights. -/
theorem weighted_level_sum [Nonempty ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    {m : ℕ} (hm : (univ.filter (fun i => a i = 0)).card ≤ m + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (s : Finset (ι → ℕ)), (∀ k ∈ s, ∑ i, k i = N) →
      (∑ k ∈ s, Real.exp (-(∑ i, 2 * a i * k i))) ≤ C * ((N : ℝ) + 1) ^ m := by
  obtain ⟨j, hj⟩ := exists_drop_coord a hm
  have hpos : 0 < ∏ i, geomFactor (a i) := prod_pos fun i _ => geomFactor_pos (ha i)
  refine ⟨_, hpos, ?_⟩
  intro N s hs
  let Z := (univ.filter (fun i => a i = 0)).erase j
  apply (weighted_grid_projection a ha hs j).trans
  calc
    _ ≤ ∏ i, geomFactor (a i) * (if i ∈ Z then (N : ℝ) + 1 else 1) := by
      refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) ?_
      intro i _
      apply (weighted_line_sum (ha i) (if i = j then 0 else N)).trans
      by_cases hi : i = j
      · simp [Z, hi]
      · simp [Z, hi]
    _ = (∏ i, geomFactor (a i)) * ((N : ℝ) + 1) ^ Z.card := by
      rw [prod_mul_distrib, ← prod_filter (fun i => i ∈ Z) (fun _ => (N : ℝ) + 1)]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by simp : 1 ≤ (N : ℝ) + 1) hj) hpos.le

end UniformSkoda
