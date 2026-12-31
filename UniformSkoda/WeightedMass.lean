module

public import UniformSkoda.WeightedLower
import Mathlib.Tactic

/-!
# Chart masses and nonvanishing units

The upper bound in Li, §2.6 (4), already gives bounded total mass after
normalization. Section 3.1 uses a nowhere vanishing holomorphic factor in
a chart meeting a maximal intersection of zero-weight divisors. Its squared
norm has uniform positive lower and finite upper bounds on a fixed compact
subset. We isolate exactly where those bounds enter integrals, without
requiring the test integrands to be finite at poles.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace UniformSkoda

variable {p q : ℕ}

private theorem logBox_finite_volume (p q : ℕ) : volume (logBox p q) < ⊤ := by
  have h : logBox p q ⊆ closedBall 0 (1 + Real.pi) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨?_, hz.2.trans (by linarith [Real.pi_pos])⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1 + Real.pi)).mpr fun i => ?_
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hz.1 i).1 (hz.1 i).2)
  exact (measure_mono h).trans_lt measure_closedBall_lt_top

/-- Unnormalized weighted chart mass is `O(T^m)` uniformly for `T ≥ 1`,
including when no zero-weight branch occurs in this chart. -/
theorem weighted_innerBox_upper (q m : ℕ) (a : Option (Fin p) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hm : (Finset.univ.filter (fun i => a i = 0)).card ≤ m + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      (∫⁻ z in innerBox p q T, logWeight T a z) ≤ ENNReal.ofReal (C * T ^ m) := by
  let A := (volume (logBox p q)).toReal + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hlo : volume (logBox p q) ≤ ENNReal.ofReal A := by
    calc
      _ = ENNReal.ofReal (volume (logBox p q)).toReal :=
        (ENNReal.ofReal_toReal (logBox_finite_volume p q).ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  obtain ⟨C, hC, hc⟩ := weighted_innerBox q m a ha hm A hA
  refine ⟨C, hC, fun T hT => ?_⟩
  simpa using hc T hT (fun _ => 1) (fun _ _ => by rwa [setLIntegral_one])

/-- Comparison constants for the squared norm of the unit in §3.1,
on a fixed compact set of ambient coordinates. -/
theorem unitNorm_bounds {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsCompact K) (hne : K.Nonempty) {φ : Y → ℂ}
    (hφ : ContinuousOn φ K) (hunit : ∀ y ∈ K, φ y ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y ∈ K, c ≤ ‖φ y‖ ^ 2 ∧ ‖φ y‖ ^ 2 ≤ C := by
  have hc : ContinuousOn (fun y => ‖φ y‖ ^ 2) K := hφ.norm.pow 2
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hc
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne hc
  have hp (y) (hy : y ∈ K) := pow_pos (norm_pos_iff.mpr (hunit y hy)) 2
  exact ⟨_, _, hp x hx, hp z hz, fun _ hy => ⟨hmin hy, hmax hy⟩⟩

private lemma innerBox_meas (p q : ℕ) (T : ℝ) : MeasurableSet (innerBox p q T) := by
  rw [innerBox, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter ?_).inter ((MeasurableSet.iInter ?_).inter
    (measurableSet_le (by fun_prop) measurable_const))
  · intro i
    refine measurableSet_le measurable_const ?_
    cases i <;> simp only [depth, radial] <;> fun_prop
  · intro j
    exact measurableSet_le (by fun_prop) measurable_const

/-- Inserting the squared norm of a bounded unit increases the weighted
integral by at most the squared-norm bound. -/
theorem unit_innerBox_upper {T C : ℝ} (a : Option (Fin p) → ℝ)
    {φ : LogSpace p q → ℂ} (hφ : ∀ z ∈ innerBox p q T, ‖φ z‖ ^ 2 ≤ C)
    (f : LogSpace p q → ℝ≥0∞) :
    (∫⁻ z in innerBox p q T, ENNReal.ofReal (‖φ z‖ ^ 2) * logWeight T a z * f z) ≤
      ENNReal.ofReal C * ∫⁻ z in innerBox p q T, logWeight T a z * f z := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (innerBox_meas _ _ _) ?_
  intro z hz
  rw [mul_assoc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hφ z hz)) _

/-- The matching lower bound. Only a single chart needs to contribute
a lower bound for the normalization in (2). -/
theorem unit_innerBox_lower {T c : ℝ} (a : Option (Fin p) → ℝ)
    {φ : LogSpace p q → ℂ} (hφ : ∀ z ∈ innerBox p q T, c ≤ ‖φ z‖ ^ 2)
    (f : LogSpace p q → ℝ≥0∞) :
    ENNReal.ofReal c * (∫⁻ z in innerBox p q T, logWeight T a z * f z) ≤
      ∫⁻ z in innerBox p q T, ENNReal.ofReal (‖φ z‖ ^ 2) * logWeight T a z * f z := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (innerBox_meas _ _ _) ?_
  intro z hz
  rw [mul_assoc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hφ z hz)) _

end UniformSkoda
