module

public import UniformSkoda.Snc.ClassMeasure
import UniformSkoda.TestFunction.Divisor

/-!
# Li (4) on overlapping polydiscs

In each chart the logarithm of the full monomial differs from the same
weighted sum of global logarithmic defining functions by a continuous
term. This term stays bounded on the closed half-polydisc. Components
missing from the chart contribute only to that term. All orders can be
arbitrary real numbers.
-/

public section
noncomputable section

open Set Metric
open scoped ENNReal

namespace UniformSkoda.Snc.Family.Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (P : S.Polydisc)

private def logMonomial (a : I → ℝ) (y : Ambient P.p P.q) : ℝ :=
  ∑ k, Real.log ‖y.1 k‖ * (2 * a (P.label k))

private theorem weight_eq_exp (a : I → ℝ) {t : ℂ} (ht : t ≠ 0)
    {z : LogSpace P.p P.q} (hz : ∀ j, z.1 j ≠ 0) :
    independentWeight (t / P.a) (a ∘ P.label) z =
      ENNReal.ofReal (Real.exp (P.logMonomial a (cartesianFibre (t / P.a) z))) := by
  rw [independentWeight, logMonomial, Real.exp_sum]
  apply congrArg ENNReal.ofReal
  exact Finset.prod_congr rfl fun k _ =>
    Real.rpow_def_of_pos (norm_pos_iff.mpr (cartesianFibre_ne_zero (div_ne_zero ht P.a_ne) hz k)) _

/-- Each labelled divisor contributes a continuous error, including
when its label is absent and the coordinate sum is empty. -/
private theorem branch_error [DecidableEq I] (a : I → ℝ) (i : I) {h : X → ℝ}
    (hh : S.DivisorFunction i h) :
    ∃ g : Ambient P.p P.q → ℝ, ContinuousOn g (ball 0 1) ∧
      ∀ y ∈ ball 0 1, (∀ k, y.1 k ≠ 0) →
        a i * Real.log (h (P.map y)) =
          (∑ k, if P.label k = i then Real.log ‖y.1 k‖ * (2 * a i) else 0) + g y := by
  by_cases hi : ∃ k, P.label k = i
  · obtain ⟨k, rfl⟩ := hi
    obtain ⟨g, hg, he⟩ := hh.log_factor P k rfl
    refine ⟨fun y => a (P.label k) * g y, continuousOn_const.mul hg.continuousOn, ?_⟩
    intro y hy hy'
    rw [he y hy, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (hy' k)))
      (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    simp [P.label.injective.eq_iff]
    ring
  · push Not at hi
    refine ⟨fun y => a i * Real.log (h (P.map y)),
      continuousOn_const.mul (hh.smooth_log_of_no_label P hi).continuousOn, ?_⟩
    intro y _ _
    simp [hi]

variable [Fintype I]

private theorem logMonomial_bound (a : I → ℝ) (h : I → X → ℝ)
    (hh : ∀ i, S.DivisorFunction i (h i)) :
    ∃ B : ℝ, ∀ y : Ambient P.p P.q, ‖y‖ < 1 / (2 : ℝ) → (∀ k, y.1 k ≠ 0) →
      |(∑ i, a i * Real.log (h i (P.map y))) - P.logMonomial a y| ≤ B := by
  classical
  choose g hg he using fun i => P.branch_error a i (hh i)
  have hsub : closedBall (0 : Ambient P.p P.q) (1 / 2 : ℝ) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨B, hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    ((continuousOn_finsetSum Finset.univ fun i _ => hg i).mono hsub)
  refine ⟨B, ?_⟩
  intro y hy hn
  have hk := ball_subset_closedBall (mem_ball_zero_iff.mpr hy)
  have hsum := Finset.sum_congr (Eq.refl (Finset.univ : Finset I))
    (fun i _ => he i y (hsub hk) hn)
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsum
  rw [hsum, logMonomial, add_sub_cancel_left]
  exact hB y hk

/-- Uniform comparison of the monomials in (4) at a common point of
the nearby fibre. The charts need not have the same branch labels. -/
theorem independentWeight_le (R : S.Polydisc) (a : I → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℂ), t ≠ 0 →
      ∀ (z : LogSpace P.p P.q) (w : LogSpace R.p R.q),
        (∀ j, z.1 j ≠ 0) → (∀ j, w.1 j ≠ 0) →
        ‖cartesianFibre (t / P.a) z‖ < 1 / (2 : ℝ) →
        ‖cartesianFibre (t / R.a) w‖ < 1 / (2 : ℝ) →
        P.param t z = R.param t w →
        independentWeight (t / P.a) (a ∘ P.label) z ≤
          ENNReal.ofReal C * independentWeight (t / R.a) (a ∘ R.label) w := by
  choose h hh using S.exists_divisorFunction
  obtain ⟨B, hB⟩ := P.logMonomial_bound a h hh
  obtain ⟨D, hD⟩ := R.logMonomial_bound a h hh
  refine ⟨Real.exp (B + D), Real.exp_pos _, ?_⟩
  intro t ht z w hz hw hp hr he
  have hu := hB _ hp (cartesianFibre_ne_zero (div_ne_zero ht P.a_ne) hz)
  have hv := hD _ hr (cartesianFibre_ne_zero (div_ne_zero ht R.a_ne) hw)
  change P.map (cartesianFibre (t / P.a) z) = R.map (cartesianFibre (t / R.a) w) at he
  rw [he] at hu
  rw [P.weight_eq_exp a ht hz, R.weight_eq_exp a ht hw,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith only [(abs_le.mp hu).1, (abs_le.mp hv).2]

end UniformSkoda.Snc.Family.Polydisc
