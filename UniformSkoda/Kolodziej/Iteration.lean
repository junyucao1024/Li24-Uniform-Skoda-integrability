module

public import UniformSkoda.Kolodziej.Tail
public import UniformSkoda.Kolodziej.Auxiliary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite limiting level

At step `k` spend width `2 C / 2^k` and use the potential with coefficient
`4⁻ᵏ`. The new Skoda test has height `2^k C ≥ (k+1) C`. Thus the next
sublevel has mass strictly smaller than the next determinant threshold.
-/

@[expose] public section
noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open MeasureTheory Set Filter

namespace UniformSkoda.Kolodziej

private def level (C : ℝ) (k : ℕ) := 5 * C - 4 * C * (1 / 2) ^ k

private theorem step (C : ℝ) (k : ℕ) :
    level C (k + 1) = level C k + 2 * (C * (1 / 2) ^ k) := by
  unfold level
  rw [pow_succ]
  ring

private theorem height {C : ℝ} (hC : 0 < C) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * C ≤ C * (1 / 2) ^ k / (1 / 4) ^ k := by
  have h : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ k := by
    exact_mod_cast (show k + 1 ≤ 2 ^ k from Nat.lt_two_pow_self)
  rw [mul_div_assoc, ← div_pow, show (1 / 2 : ℝ) / (1 / 4) = 2 by norm_num, mul_comm _ C]
  exact mul_le_mul_of_nonneg_left h hC.le

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
variable {Ω : KahlerForm n M} {μ : Measure M} {φ : M → ℝ} {α A : ℝ}

/-- Skoda integrability restricted to smooth strictly positive test metrics. -/
def SkodaBound (Ω : KahlerForm n M) (μ : Measure M) (α A : ℝ) : Prop :=
  ∀ ψ, Ω.IsPotential ψ → Normalized ψ →
    (∫⁻ x, ENNReal.ofReal (Real.exp (-α * ψ x)) ∂μ) ≤ ENNReal.ofReal A

private theorem iterate (h : Solves Ω μ φ)
    (hα : 0 < α) (hA : 0 < A) (hb : SkodaBound Ω μ α A) (k : ℕ) :
    μ.real {x | φ x < -level (scale n α A) k} < ((1 / 4 : ℝ) ^ k) ^ (n + 1) := by
  have := h.probability
  have hC := scale_pos n hα hA
  induction k with
  | zero =>
    have h₀ : level (scale n α A) 0 = scale n α A := by simp [level]; ring
    rw [h₀]
    refine lt_of_le_of_lt
      (tail hα hA h.isPotential.1.continuous.measurable (hb φ h.isPotential h.1) _) ?_
    apply lt_of_lt_of_le
      (exponential_decay (n := n) hα hA (Nat.zero_lt_succ 0) (by simp))
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  | succ k ih =>
    have hr : 0 < (1 / 4 : ℝ) ^ k := by positivity
    have hr' : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hm := ih.trans_le (pow_le_pow_of_le_one hr.le hr' (Nat.le_succ n))
    obtain ⟨ψ, hψ, hz, hsub⟩ := sublevel h (show 0 < scale n α A * (1 / 2) ^ k by positivity)
      hr hr' hm
    rw [step]
    exact lt_of_le_of_lt (measureReal_mono hsub) <| lt_of_le_of_lt
      (tail hα hA hψ.1.continuous.measurable (hb ψ hψ hz) _)
      (exponential_decay hα hA (Nat.zero_lt_succ k) (height hC k))

/-- The smooth case of Kołodziej's estimate in Li, Theorem 3.1.
All parameters on the right are uniform under variation of the manifold,
the background metric and the probability measure. -/
theorem estimate (h : Solves Ω μ φ)
    (hα : 0 < α) (hA : 0 < A) (hb : SkodaBound Ω μ α A) (x : M) :
    |φ x| ≤ 5 * scale n α A := by
  have := h.probability
  have := h.openPos
  have hC := scale_pos n hα hA
  rw [abs_of_nonpos (h.1.nonpos x), neg_le]
  by_contra! hx
  let U := {y | φ y < -(5 * scale n α A)}
  have hopen : IsOpen U := isOpen_lt h.isPotential.1.continuous continuous_const
  have hp : 0 < μ.real U := ENNReal.toReal_pos
    (hopen.measure_pos μ ⟨x, hx⟩).ne' (measure_ne_top _ _)
  have ht : Tendsto (fun k : ℕ => (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hp)).exists
  have hsub : U ⊆ {y | φ y < -level (scale n α A) k} := by
    intro y hy
    change φ y < -(5 * scale n α A) at hy
    change φ y < -(5 * scale n α A - 4 * scale n α A * (1 / 2) ^ k)
    exact hy.trans_le (neg_le_neg (sub_le_self _ (by positivity)))
  have hm := (measureReal_mono hsub).trans_lt (iterate h hα hA hb k)
  exact (hm.trans_le (pow_le_of_le_one (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) (Nat.succ_ne_zero n))).not_ge hk.le

end UniformSkoda.Kolodziej
