module

public import UniformSkoda.TestFunction.Tangent
import Mathlib.Tactic

/-!
# Choosing a small neighbouring coordinate

The product equation forces another branch to have small radius when
`h` is large compared with `|t|²`. This includes the assertion that the
middle region is empty in a single-branch chart. We take the smallest
radius and compare its `2n`-th power directly, avoiding roots of a product.
-/

public section
noncomputable section

namespace UniformSkoda.TestFunction

open Profile

variable {p q n : ℕ} {x : Ambient p q} {i : Branch p} {B r h : ℝ}

/-- Product of the squared radii of the other branches. -/
@[expose] def others (x : Ambient p q) (i : Branch p) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, ‖x.1 j‖ ^ 2

theorem norm_productMap_sq (a : ℂ) (x : Ambient p q) (i : Branch p) :
    ‖productMap a x‖ ^ 2 = ‖a‖ ^ 2 * (‖x.1 i‖ ^ 2 * others x i) := by
  rw [productMap, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow, others,
    Finset.mul_prod_erase _ (fun j => ‖x.1 j‖ ^ 2) (Finset.mem_univ i)]

/-- The two bounds used from `h = |zᵢ|² exp(g)` and the fibre equation. -/
theorem height_comparison {a : ℂ} {g : ℝ} (ha : a ≠ 0)
    (hl : Real.exp (-g) ≤ B) (hu : Real.exp g / ‖a‖ ^ 2 ≤ B)
    (he : h = ‖x.1 i‖ ^ 2 * Real.exp g) :
    ‖x.1 i‖ ^ 2 ≤ B * h ∧ h * others x i ≤ B * ‖productMap a x‖ ^ 2 := by
  rw [he, norm_productMap_sq a x i]
  constructor
  · rw [← mul_assoc, mul_comm B, mul_assoc]
    apply le_mul_of_one_le_right (sq_nonneg _)
    rw [Real.exp_neg] at hl
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mp hl
  · have h' := (div_le_iff₀ (by positivity : 0 < ‖a‖ ^ 2)).mp hu
    have h'' : 0 ≤ others x i := Finset.prod_nonneg (fun _ _ => sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_left h' (mul_nonneg (sq_nonneg ‖x.1 i‖) h'')]

theorem minimal_branch (hx : ‖x‖ ≤ 1) (hd : p ≤ n) (hs : others x i < 1) :
    ∃ j, i ≠ j ∧ (‖x.1 j‖ ^ 2) ^ n ≤ others x i := by
  let s := Finset.univ.erase i
  have hne : s.Nonempty := by
    by_contra! he
    change (∏ j ∈ s, ‖x.1 j‖ ^ 2) < 1 at hs
    simp [he] at hs
  obtain ⟨j, hj, hj'⟩ := Finset.exists_min_image s (fun k => ‖x.1 k‖ ^ 2) hne
  refine ⟨j, (Finset.mem_erase.mp hj).1.symm, ?_⟩
  have hle : ‖x.1 j‖ ≤ 1 := (norm_le_pi_norm x.1 j).trans ((norm_fst_le x).trans hx)
  have hcard : s.card = p := by
    simp [s, Branch]
  calc
    _ ≤ (‖x.1 j‖ ^ 2) ^ s.card :=
      pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hle) (hcard.le.trans hd)
    _ = ∏ _k ∈ s, ‖x.1 j‖ ^ 2 := (Finset.prod_const _).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) hj'

/-- A uniform lower cutoff in the middle range of Lemma 2.1. -/
@[expose] def threshold (n : ℕ) (B : ℝ) : ℝ := B * (B ^ 2) ^ n

theorem others_small (hn : 0 < n) (hB : 1 < B) (hh : 0 < h)
    (hl : threshold n B * r ^ 2 ≤ h) (hp : h * others x i ≤ B * r ^ 2) :
    (B ^ 2) ^ n * others x i ≤ 1 ∧ others x i < 1 := by
  have hb := zero_lt_one.trans hB
  have hc : 1 < (B ^ 2) ^ n :=
    one_lt_pow₀ (one_lt_pow₀ hB (by decide)) hn.ne'
  have hsm : (B ^ 2) ^ n * others x i ≤ 1 := by
    apply le_of_mul_le_mul_left _ hh
    rw [mul_one, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (B ^ 2) ^ n)).trans ?_
    simpa only [threshold, mul_left_comm, mul_assoc, mul_comm] using hl
  refine ⟨hsm, lt_of_not_ge fun hle => ?_⟩
  exact hc.not_ge ((le_mul_of_one_le_right (by positivity) hle).trans hsm)

theorem weight_secondary (hn : 0 < n) (hB : 1 < B) (hh : 0 < h) (hr : 0 < r)
    (hp : h * others x i ≤ B * r ^ 2) {j : Branch p}
    (hj : (‖x.1 j‖ ^ 2) ^ n ≤ others x i) :
    ‖x.1 j‖ ^ 2 * traceWeight n (-Real.log r) (Real.log h) ≤ B := by
  have hb := zero_lt_one.trans hB
  rw [traceWeight_log_ratio n hr hh, one_div]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)).trans ?_
  apply le_of_pow_le_pow_left₀ hn.ne' hb.le
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hn.ne']
  refine le_trans ?_ (le_self_pow₀ hB.le hn.ne')
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right hj hh.le).trans ((mul_comm _ h).le.trans hp)

/-- A single vector works for both the control of the smooth error
and the lower bound on the squared gradient. -/
theorem choose_pair (hn : 0 < n) (hd : p ≤ n) (hB : 1 < B) (hx : ‖x‖ ≤ 1)
    (hh : 0 < h) (hr : 0 < r) (hi : ‖x.1 i‖ ^ 2 ≤ B * h)
    (hp : h * others x i ≤ B * r ^ 2) (hl : threshold n B * r ^ 2 ≤ h)
    (hu : B ^ 3 * h ≤ 1) :
    ∃ j, i ≠ j ∧ B * ‖pairVector x i j‖ ≤ 1 ∧
      ‖pairVector x i j‖ ^ 2 * traceWeight n (-Real.log r) (Real.log h) ≤ B := by
  have hb := zero_lt_one.trans hB
  obtain ⟨hsm, hs⟩ := others_small hn hB hh hl hp
  obtain ⟨j, hij, hj⟩ := minimal_branch hx hd hs
  refine ⟨j, hij, ?_, ?_⟩
  · have hj' : B ^ 2 * ‖x.1 j‖ ^ 2 ≤ 1 := by
      apply le_of_pow_le_pow_left₀ hn.ne' zero_le_one
      rw [one_pow, mul_pow]
      exact (mul_le_mul_of_nonneg_left hj (by positivity)).trans hsm
    have hi' : B ^ 2 * ‖x.1 i‖ ^ 2 ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hi (sq_nonneg B)).trans ?_
      rwa [← mul_assoc, ← pow_succ]
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow, mul_pow]
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_pairVector_le x i j) 2) (sq_nonneg B)).trans ?_
    rw [max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _), mul_max_of_nonneg _ _ (sq_nonneg B)]
    exact max_le hi' hj'
  · have hi' : ‖x.1 i‖ ^ 2 * traceWeight n (-Real.log r) (Real.log h) ≤ B := by
      rw [traceWeight_log_ratio n hr hh]
      refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)).trans ?_
      rwa [← div_eq_mul_inv, div_le_iff₀ hh]
    have hw := (traceWeight_pos n (-Real.log r) (Real.log h)).le
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_pairVector_le x i j) 2) hw).trans ?_
    rw [max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _), max_mul_of_nonneg _ _ hw]
    exact max_le hi' (weight_secondary hn hB hh hr hp hj)

end UniformSkoda.TestFunction
