module

public import PshLines.FirstPass.HarmonicDiscPsh
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-!
# Convex profiles and the order along an exceptional divisor

We study a radial subharmonic function on a long annulus and its values
in two fixed end bands. We also compute the order of the base parameter
along the exceptional divisor in the blowup used in Li's Lemma 2.6.
-/

public section
noncomputable section

open Set Filter InnerProductSpace PshLines
open scoped Topology

namespace UniformSkoda.Comparison

/-- A convex profile on `[0,T]` with both endpoint values zero. -/
@[expose] def valley (T x : ℝ) : ℝ := max (-x) (x - T)

theorem valley_convex (T : ℝ) : ConvexOn ℝ (Icc 0 T) (valley T) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [valley, smul_eq_mul]
  apply max_le
  · have hx := mul_le_mul_of_nonneg_left (le_max_left (-x) (x - T)) ha
    have hy := mul_le_mul_of_nonneg_left (le_max_left (-y) (y - T)) hb
    linarith
  · have hx := mul_le_mul_of_nonneg_left (le_max_right (-x) (x - T)) ha
    have hy := mul_le_mul_of_nonneg_left (le_max_right (-y) (y - T)) hb
    linarith [congrArg (fun r : ℝ => r * T) hab]

theorem valley_end_bands {T x B : ℝ} (hx : x ∈ Icc 0 T) (h : x ≤ B ∨ T - x ≤ B) :
    |valley T x| ≤ B := by
  have hB : 0 ≤ B := by rcases h with h | h <;> linarith [hx.1, hx.2]
  refine abs_le.mpr ⟨?_, max_le (by linarith [hx.1, hx.2]) (by linarith [hx.1, hx.2])⟩
  rcases h with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

@[simp] theorem valley_middle (T : ℝ) : valley T (T / 2) = -(T / 2) :=
  max_eq_left (by linarith)

/-- The profile stays above `-B` on both end bands and falls below `-C`
at the midpoint of every sufficiently long interval. -/
theorem unbounded_depth (B C : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ T in atTop, 2 * B < T ∧ ConvexOn ℝ (Icc 0 T) (valley T) ∧
      (∀ x ∈ Icc 0 T, valley T x ≤ 0) ∧
      (∀ x ∈ Icc 0 T, x ≤ B ∨ T - x ≤ B → |valley T x| ≤ B) ∧
      T / 2 ∈ Ioo 0 T ∧ valley T (T / 2) < -C := by
  filter_upwards [eventually_gt_atTop (2 * B), eventually_gt_atTop (2 * C)] with T h k
  refine ⟨h, valley_convex _, ?_, fun _ hx => valley_end_bands hx, ⟨by linarith,
    by linarith⟩, by rw [valley_middle]; linarith⟩
  intro x hx
  exact max_le (neg_nonpos.mpr hx.1) (sub_nonpos.mpr hx.2)

/-- This profile is realized by a PSH function on the punctured plane. -/
theorem valley_psh (T : ℝ) :
    PlurisubharmonicOn (fun z : ℂ => (valley T (-Real.log ‖z‖) : EReal)) {z | z ≠ 0} := by
  have hl : HarmonicOnNhd (fun z : ℂ => Real.log ‖z‖) {z | z ≠ 0} := by
    intro z hz
    exact (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm hz
  have hn : HarmonicOnNhd (fun z : ℂ => -Real.log ‖z‖ - T) {z | z ≠ 0} :=
    fun z hz => (hl z hz).neg.sub (harmonicAt_const T)
  convert (HarmonicOnNhd.plurisubharmonicOn hl).max
    (HarmonicOnNhd.plurisubharmonicOn hn) using 1
  funext z
  simp only [valley, neg_neg, max_def, EReal.coe_le_coe_iff]
  split <;> rfl

/-- At any log radius, all phases give exactly the same value. -/
theorem valley_phase (T x : ℝ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    valley T (-Real.log ‖(Real.exp (-x) : ℂ) * ζ‖) = valley T x := by
  rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.log_exp, neg_neg]

/-- The parameter after blowing up the crossing of `p+1` components. -/
theorem blowup_parameter {p : ℕ} (a y : ℂ) (w : Fin p → ℂ) :
    a * y * ∏ i, (y * w i) = a * y ^ (p + 1) * ∏ i, w i := by
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
  ring

/-- Even a continuous nonvanishing factor cannot give a simple zero on a
transverse line. The unit in the initial equation may vary along the line. -/
theorem blowup_not_simple {p : ℕ} (hp : 0 < p) (w : Fin p → ℂ) (a u : ℂ → ℂ)
    (ha : ContinuousAt a 0) (hu : ContinuousAt u 0) (h0 : u 0 ≠ 0) :
    ¬ ∀ᶠ y in 𝓝 (0 : ℂ), a y * y * ∏ i, (y * w i) = u y * y := by
  intro heq
  have ht : ContinuousAt (fun y => a y * y ^ p * ∏ i, w i) 0 :=
    (ha.mul (continuousAt_id.pow p)).mul continuousAt_const
  have eq : (fun y => a y * y ^ p * ∏ i, w i) =ᶠ[𝓝[≠] (0 : ℂ)] u := by
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy0
    apply mul_right_cancel₀ (show y ≠ 0 from hy0)
    rw [← hy, blowup_parameter, pow_succ]
    ring
  have h := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_nhdsWithin_of_tendsto_nhds ht)
    (tendsto_nhdsWithin_of_tendsto_nhds hu) eq
  apply h0
  simpa [zero_pow hp.ne'] using h.symm

end UniformSkoda.Comparison
