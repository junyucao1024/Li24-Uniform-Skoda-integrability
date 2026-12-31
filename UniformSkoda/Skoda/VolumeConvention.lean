module

public import UniformSkoda.Skoda.Classical

/-!
# Euclidean volume in complex coordinates

Write `dλ = ∧ⱼ i dzⱼ ∧ dbar zⱼ`. We model this convention
by defining `noteEuclideanVolume n` to be `2^n` times the canonical real
Euclidean volume on `ℂ^n`. This module proves the Skoda estimate for that
measure definition; it does not formalize a differential-forms identity.

Because `2^n ≥ 1`, the normalized L1 hypothesis implies the standard
one. The exponent is unchanged and the exponential bound is multiplied by
`2^n`.
-/

public section

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace Skoda

/-- The measure corresponding to the chosen Euclidean convention. -/
def noteEuclideanVolume (n : ℕ) : Measure (ComplexEuclidean n) :=
  (2 : ℝ≥0∞) ^ n • (volume : Measure (ComplexEuclidean n))

theorem noteEuclideanVolume_lintegral (n : ℕ) (s : Set (ComplexEuclidean n))
    (f : ComplexEuclidean n → ℝ≥0∞) :
    (∫⁻ z in s, f z ∂noteEuclideanVolume n) =
      (2 : ℝ≥0∞) ^ n * ∫⁻ z in s, f z := by
  rw [noteEuclideanVolume, setLIntegral_smul_measure]
  rfl

/-- The classical local Skoda estimate for this volume convention. -/
theorem classicalLocalSkoda_noteEuclideanVolume (n : ℕ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ u : ComplexEuclidean n → EReal,
        PshLines.PlurisubharmonicOn u (ball 0 2) →
        (∫⁻ z in ball 0 2, (u z).abs ∂noteEuclideanVolume n) ≤ 1 →
        (∫⁻ z in ball 0 1, exponentialWeight α (u z) ∂noteEuclideanVolume n) ≤
          ENNReal.ofReal C := by
  obtain ⟨α, C, hα, hC, hbound⟩ := classicalLocalSkoda n
  refine ⟨α, (2 : ℝ) ^ n * C, hα, mul_pos (pow_pos (by norm_num) _) hC, ?_⟩
  intro u hu hnorm
  rw [noteEuclideanVolume_lintegral] at hnorm ⊢
  have hfactor : (1 : ℝ≥0∞) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hstandard : (∫⁻ z in ball 0 2, (u z).abs) ≤ 1 := by
    calc
      _ = 1 * ∫⁻ z in ball 0 2, (u z).abs := by rw [one_mul]
      _ ≤ (2 : ℝ≥0∞) ^ n * ∫⁻ z in ball 0 2, (u z).abs :=
        mul_le_mul_left hfactor _
      _ ≤ 1 := hnorm
  calc
    _ ≤ (2 : ℝ≥0∞) ^ n * ENNReal.ofReal C :=
      mul_le_mul_right (hbound u hu hstandard) _
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * C) := by
      rw [ENNReal.ofReal_mul (pow_nonneg (by norm_num) _),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

end Skoda
