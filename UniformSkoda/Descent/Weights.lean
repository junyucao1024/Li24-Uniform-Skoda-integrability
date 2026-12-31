module

public import UniformSkoda.OriginalSNC
public import UniformSkoda.PolarWeight

/-!
# Local orders as global test weights for Theorem 2.9

Only the labels of a single compact coordinate piece are needed for its
estimate. Give the other labels weight one. If the piece has no zero
order, lower one of its orders to zero. This enlarges the comparison
measure there and the new exponent is zero. These test weights are
separate from the actual orders of the canonical form.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Descent

open MeasureTheory Metric
open scoped Topology ENNReal

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] {n m : ℕ}
    {S : Snc.Family E X I (n + 1)}

/-- The local weights can be lowered to include a zero without
increasing the permitted maximum number of zeros. -/
theorem include_zero {p : ℕ} {b : Option (Fin p) → ℝ} (hb : ∀ j, 0 ≤ b j)
    (h : (Finset.univ.filter fun j => b j = 0).card ≤ m+1) :
    ∃ a : Option (Fin p) → ℝ, (∀ j, 0 ≤ a j) ∧ (∃ j, a j = 0) ∧
      (∀ j, a j ≤ b j) ∧ (Finset.univ.filter fun j => a j = 0).card ≤ m+1 := by
  by_cases he : ∃ j, b j = 0
  · exact ⟨b,hb,he,fun _ => le_rfl,h⟩
  let a := Function.update b none 0
  refine ⟨a,?_,⟨none,Function.update_self ..⟩,?_,?_⟩
  · rintro (_|j)
    · simp [a]
    simpa [a] using hb (some j)
  · rintro (_|j)
    · simpa [a] using hb none
    simp [a]
  have ht : (Finset.univ.filter fun j => a j = 0) ⊆ {none} := by
    intro j hj
    by_contra hn
    have hz := (Finset.mem_filter.mp hj).2
    have hj : j ≠ none := fun h => hn (Finset.mem_singleton.mpr h)
    unfold a at hz
    rw [Function.update_of_ne hj] at hz
    exact he ⟨j,hz⟩
  exact (Finset.card_le_card ht).trans (by simp)

theorem extend_weights (P : S.Polydisc) {b : Option (Fin P.p) → ℝ} (hb : ∀ j, 0 ≤ b j)
    (h : (Finset.univ.filter fun j => b j = 0).card ≤ m+1) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∃ i, a i = 0) ∧
      (∀ j, a (P.label j) ≤ b j) ∧ S.exponent a ≤ m := by
  obtain ⟨w,hw,⟨j,hj⟩,hle,hc⟩ := include_zero hb h
  let a := Function.extend P.label w (fun _ => 1)
  have ha (k) : a (P.label k) = w k := P.label.injective.extend_apply _ _ _
  have h' (i) (hi : i ∉ range P.label) : a i = 1 := Function.extend_apply' _ _ _ hi
  refine ⟨a,?_,⟨P.label j,(ha j).trans hj⟩,fun k => (ha k).trans_le (hle k),?_⟩
  · intro i
    by_cases hi : i ∈ range P.label
    · obtain ⟨k,rfl⟩ := hi
      rw [ha]
      exact hw _
    rw [h' i hi]; exact zero_le_one
  apply Finset.sup_le
  intro J hJ
  have hz : ∀ i ∈ J, a i = 0 := (Finset.mem_filter.mp hJ).2.2.2
  have hs : J ⊆ (Finset.univ.filter fun k => w k = 0).image P.label := by
    intro i hi
    by_cases hi' : i ∈ range P.label
    · obtain ⟨k,rfl⟩ := hi'
      exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (ha k).symm.trans (hz _ hi)⟩,rfl⟩
    exact (one_ne_zero ((h' i hi').symm.trans (hz i hi))).elim
  have ht := (Finset.card_le_card hs).trans (Finset.card_image_le.trans hc)
  exact Nat.sub_le_iff_le_add.mpr ht

omit [Fintype I] in
theorem core_small (P : S.Polydisc) : P.core ⊆ P.small := by
  apply image_mono
  intro z hz
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,pi_norm_lt_iff (by norm_num)]
  refine ⟨fun i => (hz.1 i).trans_lt ?_,hz.2.trans_lt (by norm_num)⟩
  rw [Real.exp_neg,one_div,inv_lt_inv₀ (by positivity) (by positivity)]
  have h := Real.add_one_le_exp ((P.p : ℝ)+4)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) P.p]

omit [Fintype I] in
theorem weight_le (P : S.Polydisc) {a : I → ℝ} {b : Option (Fin P.p) → ℝ}
    (ha : ∀ j, a (P.label j) ≤ b j) {t : ℂ} (ht : t ≠ 0)
    {z : LogSpace P.p P.q} (hz : z ∈ independentDomain P.p P.q (t / P.a)) :
    independentWeight (t / P.a) b z * polarDensity z ≤ P.classDensity a t z := by
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  apply Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  intro i _
  have h := norm_pos_iff.mpr (cartesianFibre_ne_zero (div_ne_zero ht P.a_ne) hz.1 i)
  have hi := norm_le_pi_norm (cartesianFibre (t / P.a) z).1 i
  exact Real.rpow_le_rpow_of_exponent_ge h
    ((hi.trans (norm_fst_le _)).trans (mem_ball_zero_iff.mp hz.2).le)
    (mul_le_mul_of_nonneg_left (ha i) (by norm_num))

end UniformSkoda.Descent
