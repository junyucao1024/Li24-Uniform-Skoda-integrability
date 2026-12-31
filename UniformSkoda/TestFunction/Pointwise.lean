module

public import UniformSkoda.TestFunction.Choice
public import UniformSkoda.TestFunction.LogFactor
public import UniformSkoda.TestFunction.Metric
import Mathlib.Tactic

/-!
# The two pointwise estimates of §2.1

All geometric constants here use a common majorant `B > 1`. We obtain
the lower bound for the squared gradient from the product equation and
the upper bound for the Levi trace from the smooth correction alone.
-/

public section
noncomputable section

open Filter
open scoped Topology

namespace UniformSkoda.TestFunction

open Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

/-- Numerical consequence of a large directional derivative in a short
direction. No bound on the derivatives of the frame is required. -/
theorem energy_lower_of_vector {f : E → ℝ} {x v : E} {e : Fin n → E}
    {B W : ℝ} (hb : 0 < B) (hw : 0 ≤ W)
    (hc : ∃ c : Fin n → ℂ, ∑ j, c j • e j = v ∧ ∑ j, ‖c j‖ ^ 2 ≤ B * ‖v‖ ^ 2)
    (hv : ‖v‖ ^ 2 * W ≤ B) (hd : 1 ≤ fderiv ℝ f x v) :
    (B ^ 2)⁻¹ * W ≤ frameEnergy f x e := by
  obtain ⟨c, he, hc⟩ := hc
  have ha := sq_fderiv_le f x e c
  rw [he] at ha
  have ha' : 1 ≤ B * ‖v‖ ^ 2 * frameEnergy f x e :=
    (one_le_pow₀ hd).trans (ha.trans
      (mul_le_mul_of_nonneg_right hc (frameEnergy_nonneg _ _ _)))
  rw [inv_mul_le_iff₀ (by positivity)]
  calc
    W ≤ (B * ‖v‖ ^ 2 * frameEnergy f x e) * W := le_mul_of_one_le_left hw ha'
    _ = B * (‖v‖ ^ 2 * W) * frameEnergy f x e := by ring
    _ ≤ _ := by
      rw [sq B]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hb.le)
        (frameEnergy_nonneg _ _ _)

/-- Bound for the real trace of the logarithm. -/
@[expose] def traceBound (n : ℕ) (B : ℝ) : ℝ := n * (2 * B * B)

theorem traceBound_pos (hn : 0 < n) {B : ℝ} (hB : 1 < B) : 0 < traceBound n B := by
  have hb := zero_lt_one.trans hB
  unfold traceBound
  positivity

theorem threshold_pos (n : ℕ) {B : ℝ} (hB : 1 < B) : 0 < threshold n B := by
  have hb := zero_lt_one.trans hB
  unfold threshold
  positivity

variable {p q : ℕ} {x : Ambient p q} {i : Branch p} {B : ℝ} {a : ℂ}
  {h g : Ambient p q → ℝ} {Q : Ambient p q → ℝ} {e : Fin n → Ambient p q}

/-- Li's calculation on a fibre, before Lemma 2.1. The output is valid
for every unit frame of the induced Hermitian metric. -/
theorem local_estimates (hn : 0 < n) (hd : p ≤ n) (hB : 1 < B)
    (hx : ‖x‖ ≤ 1) (ht : productMap a x ≠ 0)
    (hg : ContDiffAt ℝ 2 g x)
    (he : ∀ᶠ y in 𝓝 x, h y = ‖y.1 i‖ ^ 2 * Real.exp (g y))
    (hl : Real.exp (-g x) ≤ B) (hu : Real.exp (g x) / ‖a‖ ^ 2 ≤ B)
    (hdg : ‖fderiv ℝ g x‖ ≤ B) (hdg' : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ B)
    (hQ : ∀ v, ‖v‖ ^ 2 ≤ B * Q v ∧ Q v ≤ B * ‖v‖ ^ 2)
    (hf : IsFrame Q (tangent a x) e) :
    leviTrace (Real.log ∘ h) x e ≤ traceBound n B ∧
      (threshold n B * ‖productMap a x‖ ^ 2 ≤ h x → B ^ 3 * h x ≤ 1 →
      (B ^ 2)⁻¹ * traceWeight n (-Real.log ‖productMap a x‖) (Real.log (h x)) ≤
        frameEnergy (Real.log ∘ h) x e) := by
  have hi := factor_ne_zero ht i
  have ha : a ≠ 0 := left_ne_zero_of_mul ht
  obtain ⟨hf', hc⟩ := hf.bounds hQ
  refine ⟨?_, ?_⟩
  · rw [leviTrace_log_factor hi hg he]
    exact leviTrace_le hdg' hf'
  intro hlow hhigh
  have he' := he.self_of_nhds
  have hh : 0 < h x := by rw [he']; positivity
  obtain ⟨hi', hp⟩ := height_comparison ha hl hu he'
  obtain ⟨j, hij, hj, hw⟩ := choose_pair hn hd hB hx hh (norm_pos_iff.mpr ht) hi' hp hlow hhigh
  apply energy_lower_of_vector (zero_lt_one.trans hB) (traceWeight_pos _ _ _).le
    (hc _ (pairVector_mem a x i j)) hw
  exact one_le_fderiv_log_factor hi hg he hij
    ((mul_le_mul_of_nonneg_right hdg (norm_nonneg _)).trans hj)

end UniformSkoda.TestFunction
