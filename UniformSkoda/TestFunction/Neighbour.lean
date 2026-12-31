module

public import UniformSkoda.TestFunction.NeighbourVolume
public import UniformSkoda.TestFunction.Profile

/-!
# Positive volume on neighbouring regular strata in Li, Lemma 2.1

For each adjacent label, choose a fixed transverse ball in a one-branch
chart, with height bounded away from zero and below half the cutoff.
An upper bound on the radii and a positive lower bound on the volume
can be chosen uniformly over all adjacent labels. The gradient and
curvature inequalities then give a uniform strict trace estimate on
these sets.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory Real
open scoped Topology ENNReal
open UniformSkoda.TestFunction.Profile

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    {d n : ℕ} {S : Family E X I d} {μ : ℂ → Measure X}
    {i j : I} {h : X → ℝ} {δ a B C : ℝ}

/-- A single chart and a fixed transverse ball work for all sufficiently
small radii. The height and mass bounds are chosen before the radii.
The neighbourhood of zero in the base may depend on those radii. -/
theorem PositiveRegularVolume.neighbour (hμ : S.PositiveRegularVolume μ)
    (hij : i ≠ j) (hmeet : (S.component i ∩ S.component j).Nonempty)
    (hc : Continuous h) (hn : ∀ x, 0 ≤ h x) (hz : ∀ x, h x = 0 ↔ x ∈ S.component i)
    (hδ : 0 < δ) :
    ∃ (P : S.Polydisc) (c ε m : ℝ), P.Framed ∧ P.p = 0 ∧ P.labels = {j} ∧
      0 < c ∧ 0 < ε ∧ 0 < m ∧ ∀ ρ : Finset I → ℝ, (∀ J, 0 < ρ J ∧ ρ J ≤ ε) →
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsCompact (P.regularPatch t) ∧
        P.regularPatch t ⊆ S.fibre t ∩ S.region ρ {j} ∧
        ENNReal.ofReal m ≤ μ t (P.regularPatch t) ∧
        ∀ x ∈ P.regularPatch t, c ≤ h x ∧ h x ≤ δ / 2 := by
  obtain ⟨P, c, hP, hp, hl, hc', hh⟩ := S.exists_neighbour_chart hij hmeet hc hn hz hδ
  obtain ⟨ε, hε, hr⟩ := P.eventually_region_of_labels hl
  obtain ⟨m, hm, hv⟩ := hμ.patch_lower_bound P hP hp
  refine ⟨P, c, ε, m, hP, hp, hl, hc', hε, hm, ?_⟩
  intro ρ hρ
  filter_upwards [hv, eventually_nhdsWithin_of_eventually_nhds
    ((P.eventually_regularBall_subset hp).and (hr ρ hρ))] with t hv ht
  have hs := P.regularPatch_subset hp ht.1
  exact ⟨P.isCompact_regularPatch hp ht.1, fun _ hx => ⟨(hs hx).1, ht.2 (hs hx)⟩, hv,
    fun _ hx => hh _ (hs hx).2⟩

/-- A single positive constant controls the radii, mass and height
for every neighbour simultaneously. Any fixed multiple of `|t|²`
eventually lies below the height on all the chosen patches. -/
theorem PositiveRegularVolume.all_neighbours (hμ : S.PositiveRegularVolume μ)
    (hc : Continuous h) (hn : ∀ x, 0 ≤ h x) (hz : ∀ x, h x = 0 ↔ x ∈ S.component i)
    (hδ : 0 < δ) (A : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : Finset I → ℝ, (∀ J, 0 < ρ J ∧ ρ J ≤ ε) →
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ j, i ≠ j → (S.component i ∩ S.component j).Nonempty →
        ∃ U : Set X, IsCompact U ∧ U ⊆ S.fibre t ∩ S.region ρ {j} ∧ ENNReal.ofReal ε ≤ μ t U ∧
          ∀ x ∈ U, ε ≤ h x ∧ A * ‖t‖ ^ 2 ≤ h x ∧ h x ≤ δ / 2 := by
  classical
  have H (j : I) : ∃ r : ℝ, 0 < r ∧ ∀ ρ : Finset I → ℝ, (∀ J, 0 < ρ J ∧ ρ J ≤ r) →
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), i ≠ j → (S.component i ∩ S.component j).Nonempty →
        ∃ U : Set X, IsCompact U ∧ U ⊆ S.fibre t ∩ S.region ρ {j} ∧ ENNReal.ofReal r ≤ μ t U ∧
          ∀ x ∈ U, r ≤ h x ∧ h x ≤ δ / 2 := by
    by_cases hadj : i ≠ j ∧ (S.component i ∩ S.component j).Nonempty
    · obtain ⟨P, c, ε, m, _, _, _, hcp, hε, hm, hP⟩ :=
        hμ.neighbour hadj.1 hadj.2 hc hn hz hδ
      refine ⟨min ε (min c m), lt_min hε (lt_min hcp hm), fun ρ hρ => ?_⟩
      filter_upwards [hP ρ (fun J => ⟨(hρ J).1, (hρ J).2.trans (min_le_left _ _)⟩)] with t ht
      intro _ _
      exact ⟨P.regularPatch t, ht.1, ht.2.1,
        (ENNReal.ofReal_le_ofReal (min_le_of_right_le (min_le_right _ _))).trans ht.2.2.1,
        fun x hx => ⟨min_le_of_right_le (min_le_of_left_le (ht.2.2.2 x hx).1),
          (ht.2.2.2 x hx).2⟩⟩
    · exact ⟨1, zero_lt_one, fun _ _ => .of_forall fun _ h₁ h₂ => (hadj ⟨h₁, h₂⟩).elim⟩
  choose r hr hpatch using H
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ r ⟨i, Finset.mem_univ _⟩
  have hmin (j : I) := hk j (Finset.mem_univ _)
  refine ⟨r k, hr k, ?_⟩
  intro ρ hρ
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℂ), A * ‖t‖ ^ 2 < r k :=
    (show ContinuousAt (fun t : ℂ => A * ‖t‖ ^ 2) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hr k)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hsmall,
    eventually_all.mpr fun j => hpatch j ρ fun J => ⟨(hρ J).1, (hρ J).2.trans (hmin j)⟩]
    with t ht hall
  intro j hij hmeet
  obtain ⟨U, hU, hs, hm, hh⟩ := hall j hij hmeet
  refine ⟨U, hU, hs, (ENNReal.ofReal_le_ofReal (hmin j)).trans hm, ?_⟩
  intro x hx
  have hlo := (hmin j).trans (hh x hx).1
  exact ⟨hlo, ht.le.trans hlo, (hh x hx).2⟩

/-- The positive-volume patches lie in the region of the trace lower
bound and at a fixed distance from the cutoff in logarithmic coordinates.
The scalar implication is pointwise, so the frame can vary arbitrarily. -/
theorem PositiveRegularVolume.neighbour_trace (hμ : S.PositiveRegularVolume μ)
    (hc : Continuous h) (hnn : ∀ x, 0 ≤ h x) (hz : ∀ x, h x = 0 ↔ x ∈ S.component i)
    (hδ : 0 < δ) (A D : ℝ) (hn : 0 < n) (hC : 0 < C) (ha : 0 < a) (hgap : B < C * a) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ ρ : Finset I → ℝ, (∀ J, 0 < ρ J ∧ ρ J ≤ ε) →
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ j, i ≠ j → (S.component i ∩ S.component j).Nonempty →
        ∃ U : Set X, IsCompact U ∧ U ⊆ S.fibre t ∩ S.region ρ {j} ∧ ENNReal.ofReal ε ≤ μ t U ∧
          ∀ x ∈ U, ε ≤ h x ∧ A * ‖t‖ ^ 2 ≤ h x ∧ h x ≤ δ / 2 ∧
          ∀ e k : ℝ, a * traceWeight n (logLength t) (log (h x)) ≤ e → k ≤ B →
            c ≤ traceValue n C D (log δ) (logLength t) (log (h x)) e k := by
  obtain ⟨ε, hε, hall⟩ := hμ.all_neighbours hc hnn hz hδ A
  have htwo := log_pos (show (1 : ℝ) < 2 by norm_num)
  refine ⟨ε, (C * a - B) * speedFloor n C D (log δ) (log 2), hε,
    mul_pos (sub_pos.mpr hgap) (speedFloor_pos n C D (log δ) htwo), ?_⟩
  intro ρ hρ
  filter_upwards [hall ρ hρ] with t ht
  intro j hij hmeet
  obtain ⟨U, hU, hs, hm, hh⟩ := ht j hij hmeet
  refine ⟨U, hU, hs, hm, ?_⟩
  intro x hx
  obtain ⟨hle, hlo, hhi⟩ := hh x hx
  have hlog := log_le_log (hε.trans_le hle) hhi
  rw [log_div hδ.ne' (by norm_num)] at hlog
  exact ⟨hle, hlo, hhi, fun _ _ he hk => traceValue_band_ge hn hC D ha hgap he hk htwo hlog⟩

end UniformSkoda.Snc.Family
