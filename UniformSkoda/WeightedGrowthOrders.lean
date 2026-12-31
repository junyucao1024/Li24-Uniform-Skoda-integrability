module

public import UniformSkoda.WeightedGrowthFamily
public import UniformSkoda.Fibre
public import UniformSkoda.Reduction.AlgebraicModel

/-!
# Computing the exponents before ramification

Li, §3.1. A branch with coefficient order n and multiplicity m
contributes the rational exponent 2((n+1)/m−1). We recover this
expression from the chart calculation upstairs and count all minimizing
branches. For a reduced fibre with global labels the initial power is
twice the least order of the total form and the log exponent is Li's
intersection maximum. The same growth result applies directly to the
algebraic input of Theorem 1.3.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory KaehlerDifferential
open scoped Topology ENNReal

namespace UniformSkoda

variable {p N : ℕ} {e m : Option (Fin p) → ℕ}

/-- Branch contribution to the exponent of the original base radius. -/
@[expose] def branchPower (m : Option (Fin p) → ℕ) (n : Option (Fin p) → ℤ)
    (i : Option (Fin p)) : ℚ := 2 * (((n i : ℚ) + 1) / m i - 1)

private theorem branchPower_difference (hN : 0 < N) (hem : ∀ i, e i * m i = N)
    (n : Option (Fin p) → ℤ) (i : Option (Fin p)) :
    N * (branchPower m n i - massPower N (pullbackOrders e n)) =
      2 * ((pullbackOrders e n i : ℚ) - minOrder (pullbackOrders e n)) := by
  have hm : 0 < m i := Nat.pos_of_mul_pos_left ((hem i).symm ▸ hN)
  have hm' : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have he : (e i : ℚ) * m i = N := by exact_mod_cast hem i
  rw [branchPower, massPower]
  have hp : (pullbackOrders e n i : ℚ) = (e i : ℚ) * (n i + 1) - 1 := by
    unfold pullbackOrders
    push_cast
    rfl
  rw [hp]
  field_simp
  linear_combination -1 * ((n i : ℚ) + 1) * he

theorem branchPower_eq_iff (hN : 0 < N) (hem : ∀ i, e i * m i = N)
    (n : Option (Fin p) → ℤ) (i : Option (Fin p)) :
    branchPower m n i = massPower N (pullbackOrders e n) ↔
      normalizedOrders (pullbackOrders e n) i = 0 := by
  have h := branchPower_difference hN hem n i
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← sub_eq_zero, ← mul_eq_zero_iff_left hN', h, mul_eq_zero_iff_left two_ne_zero,
    sub_eq_zero, normalizedOrders]
  norm_cast
  exact sub_eq_zero.symm

/-- The minimum and its multiplicity can be computed before the base
change. No choices of roots or common degree occur in the branch values. -/
theorem massPower_minimum (hN : 0 < N) (hem : ∀ i, e i * m i = N)
    (n : Option (Fin p) → ℤ) :
    let E := massPower N (pullbackOrders e n)
    IsLeast (Set.range (branchPower m n)) E ∧
      (Finset.univ.filter (fun i => branchPower m n i = E)).card =
        logOrder (pullbackOrders e n) + 1 := by
  obtain ⟨i, hi⟩ := normalizedOrders_zero (pullbackOrders e n)
  refine ⟨⟨⟨i, (branchPower_eq_iff hN hem n i).mpr hi⟩, ?_⟩, ?_⟩
  · rintro _ ⟨j, rfl⟩
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos (α := ℚ) |>.mpr hN)
    rw [branchPower_difference hN hem n j]
    have h : minOrder (pullbackOrders e n) ≤ pullbackOrders e n j :=
      Finset.inf'_le _ (Finset.mem_univ j)
    exact mul_nonneg zero_le_two (sub_nonneg.mpr (by exact_mod_cast h))
  · rw [← card_minimizers]
    congr 1
    exact Finset.filter_congr fun j _ => branchPower_eq_iff hN hem n j

variable {I X : Type*} [Fintype I] [Nonempty I] [TopologicalSpace X] [MeasurableSpace X]
  {M : Model X} {D : M.Components I} {vol : ℂ → Measure X} {n : I → ℤ}

/-- Undo the common shift in §3.1. In the reduced case we recover the
exact exponent defined by the intersections of the minimal components. -/
theorem Model.Components.CanonicalVolume.mass_growth (hv : D.CanonicalVolume vol n) :
    MassGrowth (fun t => vol t univ) (2 * minOrder n) (D.exponent (normalizedOrders n)) := by
  obtain ⟨b, B, hb, hB, h⟩ := hv.mass_bounds
  refine ⟨b, B, hb, hB, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with t hm ht
  have ht' := norm_pos_iff.mpr (show t ≠ 0 from ht)
  have hpos : 0 < ‖t ^ (-minOrder n)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (zpow_ne_zero _ (show t ≠ 0 from ht))) _
  have he (c : ℝ) (m : ℕ) :
      ENNReal.ofReal (‖t ^ (-minOrder n)‖ ^ 2) *
        ENNReal.ofReal (c * massScale (2 * minOrder n) m t) =
      ENNReal.ofReal (c * logLength t ^ m) := by
    rw [← ENNReal.ofReal_mul hpos.le, massScale, norm_zpow, ← Real.rpow_intCast,
      ← Real.rpow_mul_natCast ht'.le _ 2]
    have hp : ‖t‖ ^ (((-minOrder n : ℤ) : ℝ) * ((2 : ℕ) : ℝ)) *
        ‖t‖ ^ ((2 * minOrder n : ℚ) : ℝ) = 1 := by
      rw [← Real.rpow_add ht']
      rw [show (_ + _ : ℝ) = 0 from ?_, Real.rpow_zero]
      push_cast
      ring
    rw [mul_left_comm _ c, ← mul_assoc _ _ (logLength t ^ m), hp, one_mul]
  simp only [shiftedVolume, smul_apply, smul_eq_mul] at hm
  constructor
  · apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hpos).ne'
      ENNReal.ofReal_ne_top).mp
    rw [he]
    exact hm.1
  · apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hpos).ne'
      ENNReal.ofReal_ne_top).mp
    rw [he]
    exact hm.2

namespace Reduction.Projective.AlgebraicFamily.Trivialization

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k l : ℕ}
    {F : AlgebraicFamily s d k}

/-- The denominator of (2) for the original algebraic trivialization
over a smooth parameter chart. Only the hypotheses of Theorem 1.3 enter. -/
theorem volume_growth (η : F.Trivialization (l + 1)) (A : CurveChart s)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = l)
    (hc : ∀ q, IsConnected (F.fibre q)) :
    ∃ (e : ℚ) (m : ℕ), m ≤ l ∧ MassGrowth (fun t => (η.analyticForm A).volume t univ) e m := by
  have hd := F.add_one_le_ambient A hs hr hc
  have hsub := F.submersive_of_smooth (Nat.add_sub_of_le hd) hs hr
  exact (F.equations A).volume_growth (η.analyticForm A) A.zero (Nat.sub_sub_self hd)
    (F.jacobianCondition A hsub) (F.eventually_isConnected_fibre A 1 zero_lt_one hc)

end Reduction.Projective.AlgebraicFamily.Trivialization

end UniformSkoda
