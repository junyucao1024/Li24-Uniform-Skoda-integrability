module

public import UniformSkoda.Model
public import UniformSkoda.WeightedMass
public import UniformSkoda.WeightedNormalize
import UniformSkoda.Coordinates

/-!
# From the local volume formula to the normalized measure

Li, §3.1. Given the exact coordinate expression of a positive fibre volume
as a monomial times the squared norm of a unit, we prove both bounds on its
total mass. The upper bound uses a finite cover. The lower bound uses a
single chart through a maximal zero-weight intersection and the disjoint
packing from `UniformSkoda.WeightedLower`. Dividing yields (4) for (2).

The coordinate expression is defined separately from the Skoda estimate.
It asserts no uniform bound on any integrals. Its derivation from a volume
form must also account for the pole orders along the central fibre.
-/

public section

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace UniformSkoda.Model

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Local unnormalized volume formula of §3.1, including support on the
fibre. The coefficient is a fixed nonvanishing continuous function on the
ambient chart. In the Calabi–Yau case it is holomorphic. -/
@[expose] def MonomialVolume (M : Model X) (vol : ℂ → Measure X)
    (a : (c : Chart X) → Option (Fin c.p) → ℝ) : Prop :=
  (∀ᶠ t in 𝓝[≠] (0 : ℂ), vol t (M.fibre t)ᶜ = 0) ∧
  ∀ c ∈ M.atlas, ∃ φ : Ambient c.p c.q → ℂ,
    ContinuousOn φ (ball 0 1) ∧ (∀ z ∈ ball 0 1, φ z ≠ 0) ∧
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x in M.fibre t ∩ c.core, f x ∂vol t) =
        ∫⁻ z in innerBox c.p c.q (c.length t),
          ENNReal.ofReal (‖φ (logParam (t / c.a) z)‖ ^ 2) *
            logWeight (c.length t) (a c) z * f (c.lift t z)

namespace MonomialVolume

variable {M : Model X} {vol : ℂ → Measure X} {m : ℕ}
    {a : (c : Chart X) → Option (Fin c.p) → ℝ}

/-- Uniform two-sided comparisons on a fixed compact subchart. -/
theorem chart_bounds (hv : M.MonomialVolume vol a) {c : Chart X} (hc : c ∈ M.atlas) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ f : X → ℝ≥0∞, Measurable f →
        let J := ∫⁻ z in innerBox c.p c.q (c.length t),
          logWeight (c.length t) (a c) z * f (c.lift t z)
        ENNReal.ofReal b * J ≤ (∫⁻ x in M.fibre t ∩ c.core, f x ∂vol t) ∧
          (∫⁻ x in M.fibre t ∩ c.core, f x ∂vol t) ≤ ENNReal.ofReal B * J := by
  obtain ⟨φ, hφ, hn, heq⟩ := hv.2 c hc
  have h0 : c.coreDomain.Nonempty := by
    refine ⟨0, fun j => ?_, ?_⟩
    · simpa using (Real.exp_pos (-(c.p + 4 : ℝ))).le
    · simp
  obtain ⟨b, B, hb, hB, h⟩ := unitNorm_bounds c.isCompact_coreDomain h0
    (hφ.mono c.coreDomain_subset) (fun y hy => hn y (c.coreDomain_subset hy))
  refine ⟨b, B, hb, hB, ?_⟩
  filter_upwards [heq, self_mem_nhdsWithin] with t ht ht0
  intro f hf
  dsimp only
  rw [ht f hf]
  exact ⟨unit_innerBox_lower (a c) (φ := fun z => φ (logParam (t / c.a) z))
      (fun _ hz => (h _ (c.logParam_mem_coreDomain ht0 hz)).1) _,
    unit_innerBox_upper (a c) (φ := fun z => φ (logParam (t / c.a) z))
      (fun _ hz => (h _ (c.logParam_mem_coreDomain ht0 hz)).2) _⟩

/-- The upper mass bound on a chart depends only on its local orders and
unit. The zero count can be strictly below the maximal value. -/
theorem chart_mass_upper (hv : M.MonomialVolume vol a) (ho : M.Orders m a)
    {c : Chart X} (hc : c ∈ M.atlas) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      vol t (M.fibre t ∩ c.core) ≤ ENNReal.ofReal (C * logLength t ^ m) := by
  obtain ⟨_, B, _, hB, hchart⟩ := hv.chart_bounds hc
  obtain ⟨D, hD, hmass⟩ := weighted_innerBox_upper c.q m (a c)
    (ho c hc).1 (ho c hc).2
  refine ⟨B * D * 2 ^ m, by positivity, ?_⟩
  filter_upwards [hchart, c.eventually_length 1] with t ht ht'
  have h := (ht (fun _ => 1) measurable_const).2
  simp only [setLIntegral_one, mul_one] at h
  apply h.trans
  apply (mul_le_mul_right (hmass _ ht'.1) _).trans
  rw [← ENNReal.ofReal_mul hB.le]
  apply ENNReal.ofReal_le_ofReal
  have hpow := pow_le_pow_left₀ (zero_le_one.trans ht'.1) ht'.2.2 m
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hD.le) hB.le).trans
  rw [mul_pow]
  exact le_of_eq (by ring)

/-- An `m`-dimensional face with weight zero gives a positive lower bound
of order `logLength t ^ m` for the full denominator in (2). -/
theorem mass_lower (hv : M.MonomialVolume vol a) (ho : M.Orders m a)
    (hm : ∃ c ∈ M.atlas, (Finset.univ.filter (fun i => a c i = 0)).card = m + 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal (b * logLength t ^ m) ≤ vol t univ := by
  obtain ⟨c, hc, hm⟩ := hm
  obtain ⟨b, _, hb, _, hchart⟩ := hv.chart_bounds hc
  obtain ⟨T₀, D, hD, hmass⟩ := weighted_innerBox_lower c.q m (a c) (ho c hc).1 hm
  refine ⟨b * D / 2 ^ m, by positivity, ?_⟩
  filter_upwards [hchart, c.eventually_length T₀, c.eventually_length 0,
    tendsto_logLength.eventually (eventually_ge_atTop 0)] with t ht ht₀ ht' hL
  have h := (ht (fun _ => 1) measurable_const).1
  simp only [setLIntegral_one, mul_one] at h
  apply le_trans _ (h.trans (measure_mono (subset_univ _)))
  apply le_trans _ (mul_le_mul_right (hmass _ ht₀.1) _)
  rw [← ENNReal.ofReal_mul hb.le]
  apply ENNReal.ofReal_le_ofReal
  have hpow := pow_le_pow_left₀ (div_nonneg hL zero_le_two)
    (show logLength t / 2 ≤ c.length t by simpa using ht'.2.1) m
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hD.le) hb.le)
  rw [div_pow]
  exact le_of_eq (by ring)

/-- A finite cover suffices for the upper mass bound. Its size is
independent of the number of log scales in each chart. -/
theorem mass_upper (hv : M.MonomialVolume vol a) (ho : M.Orders m a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      vol t univ ≤ ENNReal.ofReal (C * logLength t ^ m) := by
  classical
  obtain ⟨s, hs, hcover⟩ := M.finite_cover
  choose! A hA hlocal using fun c (hc : c ∈ s) => hv.chart_mass_upper ho (hs c hc)
  have hsum : 0 ≤ ∑ c ∈ s, A c := Finset.sum_nonneg (fun c hc => (hA c hc).le)
  refine ⟨(∑ c ∈ s, A c) + 1, by positivity, ?_⟩
  filter_upwards [hv.1, hcover, (eventually_all_finset s).mpr hlocal,
    tendsto_logLength.eventually (eventually_ge_atTop 0)] with t hnull hcov hbound hL
  have hsub : M.fibre t ⊆ ⋃ c ∈ s, M.fibre t ∩ c.core := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion₂.mpr ⟨c, hc, hx, hxc⟩
  calc
    _ ≤ vol t (M.fibre t) := by
      simpa [hnull] using measure_union_le (μ := vol t) (M.fibre t) (M.fibre t)ᶜ
    _ ≤ vol t (⋃ c ∈ s, M.fibre t ∩ c.core) := measure_mono hsub
    _ ≤ ∑ c ∈ s, vol t (M.fibre t ∩ c.core) :=
      measure_biUnion_finset_le s (fun c => M.fibre t ∩ c.core)
    _ ≤ ∑ c ∈ s, ENNReal.ofReal (A c * logLength t ^ m) := Finset.sum_le_sum hbound
    _ = ENNReal.ofReal ((∑ c ∈ s, A c) * logLength t ^ m) := by
      rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
      exact fun c hc => mul_nonneg (hA c hc).le (pow_nonneg hL _)
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hL _))

theorem mass_bounds (hv : M.MonomialVolume vol a) (ho : M.Orders m a)
    (hm : ∃ c ∈ M.atlas, (Finset.univ.filter (fun i => a c i = 0)).card = m + 1) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal (b * logLength t ^ m) ≤ vol t univ ∧
      vol t univ ≤ ENNReal.ofReal (B * logLength t ^ m) := by
  obtain ⟨b, hb, hlo⟩ := hv.mass_lower ho hm
  obtain ⟨B, hB, hhi⟩ := hv.mass_upper ho
  exact ⟨b, B, hb, hB, hlo.and hhi⟩

/-- Probability and fibre support are consequences of the volume formula. -/
theorem probability (hv : M.MonomialVolume vol a) (ho : M.Orders m a)
    (hm : ∃ c ∈ M.atlas, (Finset.univ.filter (fun i => a c i = 0)).card = m + 1) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsProbabilityMeasure (normalizedMeasure (vol t)) ∧
      normalizedMeasure (vol t) (M.fibre t)ᶜ = 0 := by
  obtain ⟨b, B, hb, _, h⟩ := hv.mass_bounds ho hm
  filter_upwards [hv.1, h, tendsto_logLength.eventually (eventually_gt_atTop 0)]
    with t hnull ht hL
  exact ⟨normalizedMeasure_probability ((ENNReal.ofReal_pos.mpr
      (mul_pos hb (pow_pos hL m))).trans_le ht.1) (ht.2.trans_lt ENNReal.ofReal_lt_top),
    normalizedMeasure_null hnull⟩

/-- The local monomial formula gives exactly the normalized upper bound
(4), for every nonnegative measurable test function. -/
theorem classUpper (hv : M.MonomialVolume vol a) (ho : M.Orders m a)
    (hm : ∃ c ∈ M.atlas, (Finset.univ.filter (fun i => a c i = 0)).card = m + 1) :
    M.ClassUpper (fun t => normalizedMeasure (vol t)) m a := by
  obtain ⟨b, hb, hlo⟩ := hv.mass_lower ho hm
  intro c hc
  obtain ⟨_, B, _, hB, hchart⟩ := hv.chart_bounds hc
  refine ⟨B / b, div_pos hB hb, ?_⟩
  filter_upwards [hlo, hchart, tendsto_logLength.eventually (eventually_gt_atTop 0)]
    with t ht h hL
  intro f hf
  exact normalizedMeasure_lintegral_le hL hb ht (h f hf).2

end MonomialVolume
end UniformSkoda.Model
