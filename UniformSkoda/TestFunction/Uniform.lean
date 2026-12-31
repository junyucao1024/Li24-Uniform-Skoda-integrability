module

public import UniformSkoda.TestFunction.FibreTrace
public import UniformSkoda.TestFunction.LowFactor

/-!
# Uniform estimates for the logarithmic height

First fix a strictly smaller polydisc. The smooth correction and its
first two derivatives are bounded there, as is the Hermitian metric in
both directions. All sufficiently large common bounds work. This last
property permits a directed open cover of the central fibre, even though
the number of charts and the point of evaluation are not fixed.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {h : X → ℝ} {i : I}

namespace AmbientMetric

/-- Pointwise estimates in some unit frame. Later the composed trace
is independent of this representative. -/
@[expose] def LogBounds (G : S.AmbientMetric) (h : X → ℝ) (B : ℝ) (x : X) : Prop :=
  ∃ F : G.UnitFrame x, B ^ 3 * h x ≤ 1 →
    F.trace (Real.log ∘ h) ≤ traceBound n B ∧
    (threshold n B * ‖S.π x‖ ^ 2 ≤ h x →
      (B ^ 2)⁻¹ * Profile.traceWeight n (logLength (S.π x)) (Real.log (h x)) ≤
      frameEnergy ((Real.log ∘ h) ∘ F.chart.map) F.z F.vectors)

end AmbientMetric

namespace DivisorFunction

private theorem smooth_bounds {p q : ℕ} {g : Ambient p q → ℝ} (a : ℂ)
    (hg : ContDiffOn ℝ ∞ g (ball 0 1)) :
    ∀ᶠ B : ℝ in atTop, ∀ z ∈ ball 0 (1 / 2 : ℝ),
      Real.exp (-g z) ≤ B ∧ Real.exp (g z) / ‖a‖ ^ 2 ≤ B ∧
      ‖fderiv ℝ g z‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ B := by
  let K := closedBall (0 : Ambient p q) (1 / 2)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hd (z) (hz : z ∈ K) : ContDiffAt ℝ 2 g z :=
    (hg.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num :
      (1 : ℝ) / 2 < 1) hz))).of_le (by simp)
  have hc : ContinuousOn g K := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (fderiv ℝ g) K := fun z hz =>
    ((hd z hz).fderiv_right (m := 1) (by decide)).continuousAt.continuousWithinAt
  have hc'' : ContinuousOn (fderiv ℝ (fderiv ℝ g)) K := fun z hz =>
    (((hd z hz).fderiv_right (m := 1) (by decide)).fderiv_right
      (m := 0) (by decide)).continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := hk.exists_bound_of_continuousOn hc.neg.rexp
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hc.rexp.div_const (‖a‖ ^ 2))
  obtain ⟨D, hD⟩ := hk.exists_bound_of_continuousOn hc'
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ g)) hc''
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop C,
    eventually_ge_atTop D, eventually_ge_atTop M] with B h₁ h₂ h₃ h₄
  intro z hz
  have hz' : z ∈ K := ball_subset_closedBall hz
  exact ⟨(Real.le_norm_self _).trans ((hA z hz').trans h₁),
    (Real.le_norm_self _).trans ((hC z hz').trans h₂),
    (hD z hz').trans h₃, (hM z hz').trans h₄⟩

private theorem no_branch (hh : S.DivisorFunction i h) (P : S.Polydisc)
    (hi : ∀ k, P.label k ≠ i) :
    ∀ᶠ B : ℝ in atTop, ∀ z ∈ ball (0 : Ambient P.p P.q) (1 / 2 : ℝ),
      1 < B ^ 3 * h (P.map z) := by
  let K := closedBall (0 : Ambient P.p P.q) (1 / 2)
  have hp (z) (hz : z ∈ K) : 0 < h (P.map z) :=
    hh.pos_of_no_label P hi (closedBall_subset_ball (by norm_num : (1 : ℝ) / 2 < 1) hz)
  have hc : ContinuousOn (h ∘ P.map) K := hh.continuous.comp_continuousOn
    (P.map.continuousOn.mono ((closedBall_subset_closedBall (by norm_num :
      (1 : ℝ) / 2 ≤ 1)).trans P.source))
  obtain ⟨D, hD⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (hc.inv₀ fun z hz => (hp z hz).ne')
  filter_upwards [eventually_gt_atTop D, eventually_ge_atTop (1 : ℝ)] with B h₁ h₂
  intro z hz
  have hz' : z ∈ K := ball_subset_closedBall hz
  have hlt : (h (P.map z))⁻¹ < B ^ 3 :=
    ((Real.le_norm_self _).trans (hD z hz')).trans_lt
      (h₁.trans_le (le_self_pow₀ h₂ (by decide)))
  exact (inv_lt_iff_one_lt_mul₀ (hp z hz')).mp hlt

theorem bounds_on_polydisc (hh : S.DivisorFunction i h) (hn : 0 < n)
    (G : S.AmbientMetric) (P : S.Polydisc) :
    ∀ᶠ B : ℝ in atTop, ∀ x ∈ P.small, S.π x ≠ 0 → G.LogBounds h B x := by
  have sub : ball (0 : Ambient P.p P.q) (1 / 2 : ℝ) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  by_cases hk : ∃ k, P.label k = i
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨g, hg, he⟩ := hh.log_factor P k hk
    obtain ⟨M, _, hm⟩ := G.bounds P
    filter_upwards [smooth_bounds P.a hg, eventually_ge_atTop M, eventually_gt_atTop (1 : ℝ)]
      with B hb hM hB
    rintro _ ⟨z, hz, rfl⟩ ht
    have hz' := sub hz
    have hz'' := ball_subset_closedBall hz'
    obtain ⟨e, hf⟩ := G.frame_on_chart P hz' ht
    refine ⟨⟨P, z, hz', rfl, e, hf⟩, fun hhigh => ?_⟩
    have hd : P.p ≤ n := by have := P.dim; omega
    have hπ : S.π (P.map z) = productMap P.a z := P.equation z hz''
    have hq : ∀ v, ‖v‖ ^ 2 ≤ B * G.lengthSq P z v ∧ G.lengthSq P z v ≤ B * ‖v‖ ^ 2 := by
      intro v
      obtain ⟨hl, hu⟩ := hm z hz'' v
      exact ⟨hl.trans (mul_le_mul_of_nonneg_right hM ((G.hermitian P hz'').nonneg v)),
        hu.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))⟩
    have hc : ContDiffAt ℝ 2 g z :=
      (hg.contDiffAt (isOpen_ball.mem_nhds hz')).of_le (by simp)
    have he' : ∀ᶠ y in 𝓝 z, (h ∘ P.map) y = ‖y.1 k‖ ^ 2 * Real.exp (g y) :=
      (isOpen_ball.eventually_mem hz').mono he
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hb z hz
    obtain ⟨hK, hE⟩ := local_estimates hn hd hB (mem_closedBall_zero_iff.mp hz'')
      (hπ.symm ▸ ht : productMap P.a z ≠ 0) hc he' h₁ h₂ h₃ h₄ hq hf
    refine ⟨hK, ?_⟩
    rw [hπ]
    exact fun hl => hE hl hhigh
  · push Not at hk
    filter_upwards [hh.no_branch P hk] with B hb
    rintro _ ⟨z, hz, rfl⟩ ht
    obtain ⟨e, hf⟩ := G.frame_on_chart P (sub hz) ht
    exact ⟨⟨P, z, sub hz, rfl, e, hf⟩, fun he => ((hb z hz).not_ge he).elim⟩

/-- A common bound on all sufficiently small fibres, chosen before the
parameter. All terms in this conclusion have now been estimated from
the original metric and the defining function. -/
theorem uniform_bounds (hh : S.DivisorFunction i h) (hn : 0 < n) (G : S.AmbientMetric) :
    ∃ B : ℝ, 1 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ x ∈ S.fibre t, G.LogBounds h B x := by
  let U := fun b : ℝ => interior {x | ∀ B ≥ b, S.π x ≠ 0 → G.LogBounds h B x}
  have hm : Monotone U := by
    intro a b hab
    exact interior_mono fun _ hx B hB ht => hx B (hab.trans hB) ht
  have hcov : S.model.fibre 0 ⊆ ⋃ b, U b := by
    intro x hx
    obtain ⟨P, _, rfl⟩ := S.exists_framed hx
    obtain ⟨b, hb⟩ := eventually_atTop.1 (hh.bounds_on_polydisc hn G P)
    refine mem_iUnion.mpr ⟨b, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [P.isOpen_small.eventually_mem P.mem_small] with y hy
    exact fun B hB ht => hb B hB y hy ht
  obtain ⟨b, hb⟩ := S.model.isCompact_central.elim_directed_cover U
    (fun _ => isOpen_interior) hcov hm.directed_le
  refine ⟨max b 2, lt_max_of_lt_right (by norm_num), ?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (S.model.eventually_subset_of_central (show IsOpen (U b) from isOpen_interior) hb),
    self_mem_nhdsWithin] with t ht hne
  intro x hx
  exact (interior_subset (ht hx) : ∀ B ≥ b, S.π x ≠ 0 → G.LogBounds h B x)
    _ (le_max_left _ _) (by rw [show S.π x = t from hx]; exact hne)

end DivisorFunction
end UniformSkoda.Snc.Family
