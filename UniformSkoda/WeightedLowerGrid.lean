module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Packing the maximal zero-weight face

For Li §3.1 it is the lower bound for total mass that is needed. Fix all
positive-weight coordinates at an integer buffer `b`. Independent zero-weight
indices can take a range of values proportional to the level. One last
zero-weight coordinate receives the remaining depth. All indices still have
a margin `b` from the faces. This combinatorial argument also covers a single
zero-weight coordinate.
-/

public section

open Finset

namespace UniformSkoda

/-- Lattice points of total depth `N` supporting the denominator lower
bound. Each positive-weight coordinate is fixed and the zero-weight
coordinates contribute the stated number of distinct points. -/
theorem weighted_grid_packing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Finset ι) {m : ℕ} (hm : Z.card = m + 1) (b N : ℕ)
    (hN : 2 * Fintype.card ι * b ≤ N) :
    ∃ s : Finset (ι → ℕ), s.card = (N / (2 * Fintype.card ι) + 1) ^ m ∧
      ∀ k ∈ s, (∑ i, k i) = N ∧ (∀ i, b ≤ k i) ∧ (∀ i ∉ Z, k i = b) := by
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < Z.card by omega)
  let M := N / (2 * Fintype.card ι)
  let t (i : ι) := if i ∈ Z.erase j then range (M + 1) else ({0} : Finset ℕ)
  let s := Fintype.piFinset t
  have hzero {x : ι → ℕ} (hx : x ∈ s) {i : ι} (hi : i ∉ Z.erase j) : x i = 0 := by
    simpa only [t, ite_eq_right hi, mem_singleton] using Fintype.mem_piFinset.mp hx i
  have hle {x : ι → ℕ} (hx : x ∈ s) (i : ι) : x i ≤ M := by
    by_cases hi : i ∈ Z.erase j
    · simpa only [t, ite_eq_left hi, mem_range, Nat.lt_succ_iff] using
        Fintype.mem_piFinset.mp hx i
    · exact (hzero hx hi).le.trans (Nat.zero_le _)
  have hsum {x : ι → ℕ} (hx : x ∈ s) : ∑ i, (b + x i) ≤ N := by
    calc
      _ ≤ ∑ _i : ι, (b + M) := sum_le_sum fun i _ => Nat.add_le_add_left (hle hx i) _
      _ = Fintype.card ι * (b + M) := by simp
      _ ≤ N := by
        have hmn : 2 * Fintype.card ι * M ≤ N := Nat.mul_div_le _ _
        nlinarith
  let fill (x : ι → ℕ) (i : ι) := b + x i + if i = j then N - ∑ l, (b + x l) else 0
  have hfill : Set.InjOn fill s := by
    intro x hx y hy h
    funext i
    by_cases hi : i = j
    · subst i
      exact (hzero hx (notMem_erase _ _)).trans (hzero hy (notMem_erase _ _)).symm
    simpa [fill, hi] using congrFun h i
  refine ⟨s.image fill, ?_, ?_⟩
  · rw [card_image_of_injOn hfill, Fintype.card_piFinset t]
    have hcard (i : ι) : (t i).card = if i ∈ Z.erase j then M + 1 else 1 := by
      unfold t
      split <;> simp
    simp_rw [hcard]
    rw [← prod_filter (fun i => i ∈ Z.erase j) (fun _ => M + 1)]
    rw [show (univ.filter fun i => i ∈ Z.erase j) = Z.erase j by ext; simp,
      prod_const, card_erase_of_mem hj, hm, Nat.add_sub_cancel]
  · intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    refine ⟨?_, fun i => ?_, fun i hi => ?_⟩
    · unfold fill
      rw [sum_add_distrib, sum_ite_eq_of_mem' _ _ _ (mem_univ j)]
      exact Nat.add_sub_of_le (hsum hx)
    · unfold fill
      omega
    · have hne : i ≠ j := by rintro rfl; exact hi hj
      simp [fill, hne, hzero hx (show i ∉ Z.erase j from fun h => hi (mem_erase.mp h).2)]

end UniformSkoda
