module

public import UniformSkoda.TestFunction.Divisor
public import UniformSkoda.TestFunction.Estimate
public import UniformSkoda.TestFunction.Low
public import UniformSkoda.TestFunction.Neighbour

/-!
# Li, Lemma 2.1 for an arbitrary positive regular volume

The dimension of a smooth fibre is `n > 0`. All constants are fixed
simultaneously for all adjacent components before choosing the radii
of the tubes and the sufficiently small parameter. We use the real
Levi trace in a unitary basis. With the standard convention
`ω = i ∑ dzⱼ ∧ d z̄ⱼ` this trace is `4n` times the ratio of
`i∂∂̄v ∧ ω^(n-1)` to `ω^n`.
-/

public section
noncomputable section

open Set Filter Real MeasureTheory UniformSkoda.TestFunction UniformSkoda.TestFunction.Profile
open scoped Topology

namespace UniformSkoda.Snc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} {S : Family E X I (n + 1)} {i : I} {h : X → ℝ}
    {μ : ℂ → Measure X}

namespace Family

/-- Li's five conclusions on a fixed fibre, with a localization
of the possible negative trace to the open part of the chosen stratum.
The frame existence clause ensures trace computations apply everywhere. -/
@[expose] def GoodTest (G : S.AmbientMetric) (μ : ℂ → Measure X)
    (i : I) (h v : X → ℝ) (δ C₂ C₃ C₄ C₅ : ℝ) (ρ : Finset I → ℝ) (t : ℂ) : Prop :=
  (∀ x ∈ S.fibre t, Nonempty (G.UnitFrame x) ∧
    (∀ F : G.UnitFrame x, ContDiffAt ℝ 2 (v ∘ F.chart.map) F.z ∧
      G.fibreTrace v x = F.trace v) ∧
    0 ≤ v x ∧ v x ≤ logLength t ∧
    (δ ≤ h x → v x = 0 ∧ G.fibreTrace v x = 0) ∧
    -C₅ ≤ G.fibreTrace v x ∧
    (C₄ * ‖t‖ ^ 2 ≤ h x → 0 ≤ G.fibreTrace v x) ∧
    (h x ≤ C₄ * ‖t‖ ^ 2 → x ∈ S.region ρ {i})) ∧
  ∀ j, i ≠ j → (S.component i ∩ S.component j).Nonempty →
    ∃ U : Set X, IsCompact U ∧ U ⊆ S.fibre t ∩ S.region ρ {j} ∧
      ENNReal.ofReal C₂ ≤ μ t U ∧
      ∀ x ∈ U, C₂ ≤ h x ∧ h x ≤ δ / 2 ∧ C₃ ≤ G.fibreTrace v x

/-- The support cutoff can be as small as desired. The form of the
potential is part of the conclusion. -/
@[expose] def HasGoodTests (G : S.AmbientMetric) (μ : ℂ → Measure X)
    (i : I) (h : X → ℝ) : Prop :=
  ∀ δ₀ : ℝ, 0 < δ₀ → ∃ C D δ C₂ C₃ C₄ C₅ ε : ℝ,
    0 < C ∧ 0 ≤ D ∧ 0 < δ ∧ δ < 1 ∧ δ ≤ δ₀ ∧
    0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < C₅ ∧ 0 < ε ∧
    ∀ ρ : Finset I → ℝ, (∀ J, 0 < ρ J ∧ ρ J ≤ ε) →
      ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        GoodTest G μ i h (testPotential n C D δ h t) δ C₂ C₃ C₄ C₅ ρ t

theorem DivisorFunction.hasGoodTests (hh : S.DivisorFunction i h)
    (hn : 0 < n) (G : S.AmbientMetric) (hμ : S.PositiveRegularVolume μ) :
    HasGoodTests G μ i h := by
  intro δ₀ hδ₀
  obtain ⟨B, hB, hbounds⟩ := hh.uniform_bounds hn G
  obtain ⟨D, hD, hlower⟩ := hh.eventually_lower_bound
  have hb := zero_lt_one.trans hB
  have hk := traceBound_pos hn hB
  have ha : 0 < (B ^ 2)⁻¹ := by positivity
  let C := coefficient ((B ^ 2)⁻¹) (traceBound n B)
  have hC : 0 < C := coefficient_pos ha hk.le
  have hgap : traceBound n B < C * (B ^ 2)⁻¹ :=
    sub_pos.mp ((coefficient_gap ha (traceBound n B)).symm ▸ zero_lt_one)
  let δ := min δ₀ ((B ^ 3)⁻¹)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hδ' : δ < 1 :=
    (min_le_right _ _).trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hB (by decide)))
  have hsmall : B ^ 3 * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ B ^ 3)).trans
      (mul_inv_cancel₀ (by positivity : B ^ 3 ≠ 0)).le
  have hA := threshold_pos n hB
  obtain ⟨r, hr, hlow⟩ := hh.eventually_low_region hA
  obtain ⟨m, hm, hpatch⟩ := hμ.all_neighbours hh.continuous hh.nonneg hh.zero_iff
    hδ (threshold n B)
  let c := (C * (B ^ 2)⁻¹ - traceBound n B) * speedFloor n C D (log δ) (log 2)
  have hc : 0 < c :=
    mul_pos (sub_pos.mpr hgap) (speedFloor_pos n C D (log δ) (log_pos (by norm_num)))
  refine ⟨C, D, δ, m, c, threshold n B, traceBound n B / 3, min r m, hC, hD, hδ,
    hδ', min_le_left _ _, hm, hc, hA, by positivity, lt_min hr hm, ?_⟩
  intro ρ hρ
  have hlength : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ ≤ exp (-D) :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuousAt_id.norm.eventually_lt continuousAt_const
        (by simpa using exp_pos (-D) : ‖id (0 : ℂ)‖ < exp (-D))).mono fun _ hlt => hlt.le)
  filter_upwards [self_mem_nhdsWithin, hlength, hbounds, hlower,
    hlow ρ (fun J => ⟨(hρ J).1, (hρ J).2.trans (min_le_left _ _)⟩),
    hpatch ρ (fun J => ⟨(hρ J).1, (hρ J).2.trans (min_le_right _ _)⟩)]
    with t hne hlen hbnd hmin hreg hnb
  have ht : t ≠ 0 := hne
  constructor
  · intro x hx
    have hl := hmin x hx
    have hpoint := hh.pointwise_test hn hB hC hgap hδ hsmall ht hx hl (hbnd x hx)
    obtain ⟨h₁, h₂, h₃, _⟩ := hpoint
    obtain ⟨F, _⟩ := hbnd x hx
    obtain ⟨hv₀, hv₁⟩ := test_bounds n hC hD hδ hδ' (norm_pos_iff.mpr ht) hlen hl
    refine ⟨⟨F⟩, ?_, hv₀, hv₁, fun hhi => ⟨test_zero _ _ _ _ hδ hhi, h₂ hhi⟩,
      h₁, h₃, hreg x hx⟩
    intro H
    have hs := hh.smooth_test ht H.chart H.inside (by rwa [H.atPoint]) C D δ
    exact ⟨hs, AmbientMetric.fibreTrace_eq H _ hs⟩
  · intro j hij hadj
    obtain ⟨U, hu, hs, huμ, hgood⟩ := hnb j hij hadj
    refine ⟨U, hu, hs, huμ, ?_⟩
    intro x hx
    obtain ⟨hmx, hlx, hux⟩ := hgood x hx
    have hx' := (hs hx).1
    exact ⟨hmx, hux, (hh.pointwise_test hn hB hC hgap hδ hsmall ht hx' (hmin x hx')
      (hbnd x hx')).2.2.2 hlx hux⟩

end Family

/-- Lemma 2.1, for every volume with a strictly positive continuous
density on the regular patches. Both the divisor height and the tests
are constructed on the given SNC family. -/
theorem lemma_2_1_of_volume (hn : 0 < n) (G : S.AmbientMetric)
    (hμ : S.PositiveRegularVolume μ) (i : I) :
    ∃ h : X → ℝ, S.DivisorFunction i h ∧ Family.HasGoodTests G μ i h := by
  obtain ⟨h, hh⟩ := S.exists_divisorFunction i
  exact ⟨h, hh, hh.hasGoodTests hn G hμ⟩

end UniformSkoda.Snc
