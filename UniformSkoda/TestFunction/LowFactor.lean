module

public import UniformSkoda.TestFunction.DivisorData
public import UniformSkoda.Snc.RegularRegions

/-!
# Dividing the squared parameter by a component height

Li §2.1, before Lemma 2.1. The quotient of the squared parameter by
the height of one component extends continuously in a neighbourhood
of each central point. In a chart through that component the factor
of its defining coordinate cancels. At any further intersection the
remaining product vanishes.
-/

public section
noncomputable section

open Set Filter Metric Real
open scoped Topology

namespace UniformSkoda.Snc.Family.DivisorFunction

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {i : I} {h : X → ℝ}

/-- The height has no zeros on a punctured fibre. -/
theorem positive_on_fibre (hh : S.DivisorFunction i h) {t : ℂ} (ht : t ≠ 0)
    {x : X} (hx : x ∈ S.fibre t) : 0 < h x :=
  hh.pos fun hi => ht ((show S.π x = t from hx).symm.trans (S.vertical i hi))

private theorem factor_at_chart (hh : S.DivisorFunction i h) (P : S.Polydisc)
    (k : Option (Fin P.p)) (hk : P.label k = i) :
    ∃ R : X → ℝ, ContinuousAt R (P.map 0) ∧
      (∀ᶠ y in 𝓝 (P.map 0), ‖S.π y‖ ^ 2 = R y * h y) ∧
      (R (P.map 0) ≠ 0 → ∀ j, P.map 0 ∈ S.component j ↔ j = i) := by
  obtain ⟨g, hg, he⟩ := hh.log_factor P k hk
  let F := fun z : Ambient P.p P.q => P.a * ∏ l ∈ Finset.univ.erase k, z.1 l
  let r := fun z : Ambient P.p P.q => ‖F z‖ ^ 2 / exp (g z)
  have h0 : (0 : Ambient P.p P.q) ∈ P.map.source :=
    P.source (mem_closedBall_self zero_le_one)
  have h0' := P.map.map_source h0
  have hsymm := P.map.left_inv h0
  have hcont : ContinuousAt P.map.symm (P.map 0) := P.map.symm.continuousAt h0'
  have hr : ContinuousAt r 0 := by
    have hc : ContinuousAt g 0 := hg.continuousOn.continuousAt (ball_mem_nhds _ zero_lt_one)
    have hf : Continuous F := by unfold F; fun_prop
    exact (hf.continuousAt.norm.pow 2).div (continuous_exp.continuousAt.comp hc) (exp_pos _).ne'
  have hr' : ContinuousAt r (P.map.symm (P.map 0)) := by rwa [hsymm]
  refine ⟨r ∘ P.map.symm, hr'.comp hcont, ?_, ?_⟩
  · have hnear : ∀ᶠ y in 𝓝 (P.map 0), P.map.symm y ∈ ball 0 1 :=
      hcont.preimage_mem_nhds (by rw [hsymm]; exact ball_mem_nhds _ zero_lt_one)
    filter_upwards [hnear, P.map.open_target.mem_nhds h0'] with y hy hy'
    let z := P.map.symm y
    have heq : P.map z = y := P.map.right_inv hy'
    have ht : S.π y = F z * z.1 k := by
      rw [← heq, P.equation _ (ball_subset_closedBall hy),
        ← Finset.mul_prod_erase Finset.univ (fun l => z.1 l) (Finset.mem_univ k)]
      unfold F
      ring
    have hh' : h y = ‖z.1 k‖ ^ 2 * exp (g z) := heq ▸ he z hy
    change ‖S.π y‖ ^ 2 = ‖F z‖ ^ 2 / exp (g z) * h y
    rw [ht, hh', norm_mul, mul_pow]
    field_simp [(exp_pos (g z)).ne']
  · intro hn j
    rw [P.branches _ (mem_closedBall_self zero_le_one)]
    constructor
    · rintro ⟨l, rfl, _⟩
      by_cases hl : l = k
      · exact hl ▸ hk
      · have hz : F 0 = 0 := by
          unfold F
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
            (show (0 : Ambient P.p P.q).1 l = 0 from rfl), mul_zero]
        exact (hn (by simp [hsymm, r, hz])).elim
    · rintro rfl
      exact ⟨k, hk, rfl⟩

/-- A continuous local factor in the equality `‖π‖² = R h`, including at
zeros of `h`. A nonzero central value can occur only on the open part
of the selected component. -/
theorem exists_local_factor (hh : S.DivisorFunction i h) {x : X} (hx : x ∈ S.fibre 0) :
    ∃ R : X → ℝ, ContinuousAt R x ∧ (∀ᶠ y in 𝓝 x, ‖S.π y‖ ^ 2 = R y * h y) ∧
      (R x ≠ 0 → ∀ j, x ∈ S.component j ↔ j = i) := by
  by_cases hi : x ∈ S.component i
  · obtain ⟨P, _, rfl⟩ := S.exists_framed hx
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp ((P.mem_labels_iff i).mpr hi)
    exact hh.factor_at_chart P k hk
  · have hp := hh.pos hi
    refine ⟨fun y => ‖S.π y‖ ^ 2 / h y, (S.continuous.continuousAt.norm.pow 2).div
      hh.continuous.continuousAt hp.ne', ?_, ?_⟩
    · filter_upwards [hh.continuous.continuousAt.eventually_ne hp.ne'] with y hy
      exact (div_mul_cancel₀ _ hy).symm
    · intro hn
      exact (hn (by simp [show S.π x = 0 from hx])).elim

/-- A uniform lower height exists on all sufficiently small fibres.
A directed cover by open sets of successively weaker bounds lets us
choose the exponent `D` before the parameter. -/
theorem eventually_lower_bound (hh : S.DivisorFunction i h) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ x ∈ S.fibre t, exp (-D) * ‖t‖ ^ 2 ≤ h x := by
  let U (m : ℕ) := interior {y | ‖S.π y‖ ^ 2 ≤ exp m * h y}
  have hm : Monotone U := by
    intro m n hmn
    exact interior_mono fun y hy => le_trans hy
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (Nat.cast_le.mpr hmn)) (hh.nonneg y))
  have hcov : S.model.fibre 0 ⊆ ⋃ m, U m := by
    intro x hx
    obtain ⟨R, hc, he, _⟩ := hh.exists_local_factor hx
    obtain ⟨m, hmx⟩ := exists_nat_gt (R x)
    have hr : R x < exp m := hmx.trans_le
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
    refine mem_iUnion.mpr ⟨m, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [he, hc.eventually_lt continuousAt_const hr] with y hy hl
    exact hy.trans_le (mul_le_mul_of_nonneg_right hl.le (hh.nonneg y))
  obtain ⟨m, hm'⟩ := S.model.isCompact_central.elim_directed_cover U
    (fun _ => isOpen_interior) hcov hm.directed_le
  refine ⟨m, Nat.cast_nonneg m, ?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (S.model.eventually_subset_of_central (show IsOpen (U m) from isOpen_interior) hm')]
    with t ht
  intro x hx
  have he : ‖S.π x‖ ^ 2 ≤ exp m * h x := interior_subset (ht hx)
  rw [show S.π x = t from hx] at he
  rwa [exp_neg, inv_mul_le_iff₀ (exp_pos _)]

end UniformSkoda.Snc.Family.DivisorFunction
