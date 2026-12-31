module

public import UniformSkoda.WeightedAxis
public import UniformSkoda.WeightedCoefficient

/-!
# Monomial factorization of the local canonical coefficient

Li, §3.1. A holomorphic function on the polydisc which has no zeros away
from the vertical hyperplanes is a monomial in those coordinates times a
unit. We prove this from the one-coordinate division lemma. The second
statement allows poles cleared by a power of the base parameter, including
on a model with a nonreduced central fibre. Neither statement requires an
a priori meromorphic extension of the reciprocal.
-/

public section

noncomputable section

open Set Metric

namespace UniformSkoda

variable {p q : ℕ}

namespace Divisor

/-- Remove all the possible vertical divisors one by one. The
factorization here holds even on the coordinate hyperplanes. -/
theorem factor (s : Finset (Option (Fin p))) {g : Ambient p q → ℂ}
    (hg : Regular g) (hne : ∀ w ∈ complement q s, g w ≠ 0) :
    ∃ (k : Option (Fin p) → ℕ) (φ : Ambient p q → ℂ),
      Regular φ ∧ (∀ w ∈ ball 0 1, φ w ≠ 0) ∧
      ∀ w ∈ ball 0 1, g w = φ w * ∏ i ∈ s, w.1 i ^ k i := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    exact ⟨fun _ => 0, g, hg, fun w hw => hne w ⟨hw, by simp⟩, fun _ _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨k, f, hf, hn, hgf⟩ := remove_axis hg hi hne
    obtain ⟨n, φ, hφ, hnφ, h⟩ := ih hf hn
    refine ⟨Function.update n i k, φ, hφ, hnφ, ?_⟩
    intro w hw
    have he : (∏ j ∈ s, w.1 j ^ Function.update n i k j) = ∏ j ∈ s, w.1 j ^ n j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    rw [Finset.prod_insert hi, Function.update_self, he, hgf w hw, h w hw, mul_left_comm]

end Divisor

variable {g φ : Ambient p q → ℂ} {n : Option (Fin p) → ℤ}

/-- Local holomorphic canonical coefficients have integral, nonnegative
orders. The unit is defined on the whole original chart. -/
theorem exists_hasOrders_of_differentiableOn (hg : DifferentiableOn ℂ g (ball 0 1))
    (hne : ∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) → g w ≠ 0) :
    ∃ (n : Option (Fin p) → ℤ) (φ : Ambient p q → ℂ),
      (∀ i, 0 ≤ n i) ∧ ContinuousOn φ (ball 0 1) ∧
        (∀ w ∈ ball 0 1, φ w ≠ 0) ∧ HasOrders g φ n := by
  obtain ⟨k, φ, hφ, hφ0, he⟩ := Divisor.factor Finset.univ
    (Divisor.regular_of_differentiableOn hg)
    (fun w hw => hne w hw.1 (fun i => hw.2 i (Finset.mem_univ i)))
  refine ⟨fun i => (k i : ℤ), φ, fun _ => Int.natCast_nonneg _, hφ.1, hφ0, ?_⟩
  intro w hw _
  simpa only [zpow_natCast] using he w hw

/-- Multiplying by a power of the base shifts each local order by that
power times the multiplicity of its component. -/
theorem HasOrders.base_power (hg : HasOrders g φ n) (a : ℂ)
    (m : Option (Fin p) → ℕ) (k : ℤ) :
    HasOrders (fun w => (a * ∏ i, w.1 i ^ m i) ^ k * g w)
      (fun w => a ^ k * φ w) (fun i => (m i : ℤ) * k + n i) := by
  intro w hw hn
  have he : (∏ i, w.1 i ^ ((m i : ℤ) * k + n i)) =
      (∏ i, w.1 i ^ m i) ^ k * (∏ i, w.1 i ^ n i) := by
    rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [zpow_add₀ (hn i), zpow_mul, zpow_natCast]
  dsimp only
  rw [hg w hw hn, mul_zpow, he]
  ac_rfl

/-- A coefficient which is holomorphic after clearing a base power has
the integer-order expansion used for the relative form. The extension
may be given separately, since the initial coefficient is only prescribed
away from the central fibre. -/
theorem exists_hasOrders_of_cleared {a : ℂ} (ha : a ≠ 0)
    (m : Option (Fin p) → ℕ) (k : ℤ) {G : Ambient p q → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1))
    (hne : ∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) → g w ≠ 0)
    (he : ∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) → G w = (a * ∏ i, w.1 i ^ m i) ^ k * g w) :
    ∃ (n : Option (Fin p) → ℤ) (φ : Ambient p q → ℂ),
      ContinuousOn φ (ball 0 1) ∧ (∀ w ∈ ball 0 1, φ w ≠ 0) ∧ HasOrders g φ n := by
  have hb (w : Ambient p q) (hn : ∀ i, w.1 i ≠ 0) : a * (∏ i, w.1 i ^ m i) ≠ 0 :=
    mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hn i))
  have hGn (w) (hw : w ∈ ball 0 1) (hn : ∀ i, w.1 i ≠ 0) : G w ≠ 0 := by
    rw [he w hw hn]
    exact mul_ne_zero (zpow_ne_zero _ (hb w hn)) (hne w hw hn)
  obtain ⟨r, ψ, _, hψ, hψ0, h⟩ := exists_hasOrders_of_differentiableOn hG hGn
  refine ⟨fun i => (m i : ℤ) * (-k) + r i, fun w => a ^ (-k) * ψ w,
    hψ.const_mul _, fun w hw => mul_ne_zero (zpow_ne_zero _ ha) (hψ0 w hw), ?_⟩
  intro w hw hn
  have h' := h.base_power a m (-k) w hw hn
  dsimp only at h'
  rw [he w hw hn, ← mul_assoc, ← zpow_add₀ (hb w hn), neg_add_cancel, zpow_zero, one_mul] at h'
  exact h'

end UniformSkoda
