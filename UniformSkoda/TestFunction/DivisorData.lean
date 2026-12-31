module

public import UniformSkoda.Snc.Family
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The defining function of a labelled component

Li §2.1, preceding Lemma 2.1. The function is defined on the entire
total space and is one outside a compact set. Each adapted polydisc
through the selected branch carries a smooth logarithm of the quotient
by the squared modulus of the corresponding local equation.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} (S : Family E X I d)

/-- Coordinate description of the global function used to build Li's
test function. The existence theorem is in `UniformSkoda.TestFunction.Divisor`. -/
structure DivisorFunction (i : I) (h : X → ℝ) : Prop where
  continuous : Continuous h
  nonneg : ∀ x, 0 ≤ h x
  zero_iff : ∀ x, h x = 0 ↔ x ∈ S.component i
  outside : ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, h x = 1
  smooth : ∀ P : S.Polydisc, ContDiffOn ℝ ∞ (h ∘ P.map) (ball 0 1)
  log_factor : ∀ (P : S.Polydisc) (k : Option (Fin P.p)), P.label k = i →
    ∃ g : Ambient P.p P.q → ℝ, ContDiffOn ℝ ∞ g (ball 0 1) ∧
      ∀ z ∈ ball 0 1, h (P.map z) = ‖z.1 k‖ ^ 2 * Real.exp (g z)

variable {S} {i : I} {h : X → ℝ}

namespace DivisorFunction

theorem pos (hh : S.DivisorFunction i h) {x : X} (hx : x ∉ S.component i) :
    0 < h x := (hh.nonneg _).lt_of_ne' ((hh.zero_iff x).not.mpr hx)

theorem pos_of_no_label (hh : S.DivisorFunction i h) (P : S.Polydisc)
    (hi : ∀ k, P.label k ≠ i) {z : Ambient P.p P.q} (hz : z ∈ ball 0 1) :
    0 < h (P.map z) := by
  apply hh.pos
  rw [P.branches _ (ball_subset_closedBall hz)]
  exact fun ⟨k, he, _⟩ => hi k he

theorem smooth_log_of_no_label (hh : S.DivisorFunction i h) (P : S.Polydisc)
    (hi : ∀ k, P.label k ≠ i) : ContDiffOn ℝ ∞ (Real.log ∘ h ∘ P.map) (ball 0 1) :=
  (hh.smooth P).log fun _ hz => (hh.pos_of_no_label P hi hz).ne'

/-- Away from any prescribed open neighbourhood of the divisor the
defining function is bounded from above and bounded away from zero. -/
theorem comparable (hh : S.DivisorFunction i h) {U : Set X} (ho : IsOpen U)
    (hs : S.component i ⊆ U) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x ∉ U, a ≤ h x ∧ h x ≤ b := by
  obtain ⟨K, hk, he⟩ := hh.outside
  rcases (K \ U).eq_empty_or_nonempty with h | hn
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun x hx => ?_⟩
    have hn : x ∉ K := fun h' => Set.notMem_empty x (h ▸ (show x ∈ K \ U from ⟨h', hx⟩))
    rw [he x hn]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨y, hy, hmin⟩ := (hk.diff ho).exists_isMinOn hn hh.continuous.continuousOn
  obtain ⟨z, _, hmax⟩ := (hk.diff ho).exists_isMaxOn hn hh.continuous.continuousOn
  have hp := hh.pos (fun hm => hy.2 (hs hm))
  refine ⟨min 1 (h y), max 1 (h z), lt_min zero_lt_one hp, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro x hx
  by_cases hm : x ∈ K
  · exact ⟨(min_le_right _ _).trans (hmin ⟨hm, hx⟩), (hmax ⟨hm, hx⟩).trans (le_max_right _ _)⟩
  · rw [he x hm]
    exact ⟨min_le_left _ _, le_max_left _ _⟩

end DivisorFunction

end UniformSkoda.Snc.Family
