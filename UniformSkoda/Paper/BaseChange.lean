module

public import UniformSkoda.Paper.Parameter
public import UniformSkoda.Paper.Scaling

/-!
# Uniformity under holomorphic changes of base

Li §3.2. For `t = f τ` take any nonconstant holomorphic germ at zero
fixing zero. This includes a power map and changes of the initial
parameter. The probability measure is computed in a local inverse
branch at the given nonzero point. All branches give the same answer.
The estimate also allows any fixed positive normalization factor in
the Fubini–Study potential.
-/

public section
noncomputable section
open Set Filter Metric Topology MeasureTheory KaehlerDifferential
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Paper

variable {f : ℂ → ℂ}

/-- For a nonconstant germ, both the parameter and its derivative are
nonzero sufficiently near zero on the punctured disc. -/
theorem punctured_regular (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0) :
    Tendsto f (𝓝[≠] 0) (𝓝[≠] 0) ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv f z ≠ 0 := by
  constructor
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left hn⟩
    simpa only [h0] using hf.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  · apply hf.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro he
    apply hn
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and he)
    have hc : DifferentiableOn ℂ f (ball 0 r) :=
      fun _ hx => (h hx).1.differentiableAt.differentiableWithinAt
    have hd : EqOn (deriv f) 0 (ball 0 r) := fun _ hx => (h hx).2
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
    exact (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected hc hd
      hz (mem_ball_self hr)).trans h0

/-- The logarithms differ by a bounded term after multiplication by the
order of ramification. In fact, that term has a finite limit. -/
theorem logLength_germ (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0) :
    ∃ (N : ℕ) (c : ℝ), 0 < N ∧
      Tendsto (fun z => logLength (f z) - N * logLength z) (𝓝[≠] 0) (𝓝 c) := by
  obtain ⟨N, g, hg, hg0, he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  refine ⟨N, logLength (g 0), Nat.pos_of_ne_zero ?_, ?_⟩
  · intro h
    have hh := he.self_of_nhds
    simp [h, h0, hg0.symm] at hh
  have hc : ContinuousAt (logLength ∘ g) 0 :=
    (hg.continuousAt.norm.log (norm_ne_zero_iff.mpr hg0)).neg
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds] with z hz hz0 hgz
  have hzn : z ≠ 0 := hz0
  simp only [Function.comp_apply, logLength, hz, sub_zero, smul_eq_mul, norm_mul, norm_pow,
    Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hzn)) (norm_ne_zero_iff.mpr hgz),
    Real.log_pow]
  ring

/-- An upper comparison suffices to rescale the exponent. -/
theorem eventual_rescaling (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0) {b : ℝ} (hb : 0 < b) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ f z ∧ deriv f z ≠ 0 ∧
      f z ≠ 0 ∧ 0 < logLength z ∧ 0 < logLength (f z) ∧
        b / logLength z * logLength (f z) ≤ B := by
  obtain ⟨ht, hd⟩ := punctured_regular hf h0 hn
  obtain ⟨N, c, _, h⟩ := logLength_germ hf h0 hn
  refine ⟨b * (N + 1), by positivity, ?_⟩
  filter_upwards [hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, hd,
    ht.eventually self_mem_nhdsWithin, tendsto_logLength.eventually (eventually_gt_atTop 0),
    (tendsto_logLength.comp ht).eventually (eventually_gt_atTop 0),
    h.eventually (gt_mem_nhds (lt_add_one c)),
    tendsto_logLength.eventually (eventually_ge_atTop (c + 1))] with z hz hdz hz0 hL hP h₁ h₂
  refine ⟨hz, hdz, hz0, hL, hP, ?_⟩
  have he : logLength (f z) ≤ (N + 1) * logLength z := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hL, mul_assoc]
  exact mul_le_mul_of_nonneg_left he hb.le

/-- New coordinate germs are allowed to have any behaviour away from the
specified point. They need only invert `f` in its neighbourhood. -/
@[expose] def InverseAt (f ρ : ℂ → ℂ) (z : ℂ) : Prop :=
  AnalyticAt ℂ ρ (f z) ∧ ∀ᶠ y in 𝓝 z, ρ (f y) = y

theorem exists_inverseAt {z : ℂ} (hf : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) :
    ∃ ρ, InverseAt f ρ z :=
  ⟨_, hf.analyticAt_localInverse hd, hf.hasStrictDerivAt.eventually_left_inverse hd⟩

theorem InverseAt.deriv_eq {z : ℂ} {ρ : ℂ → ℂ} (h : InverseAt f ρ z)
    (hf : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) : deriv ρ (f z) = (deriv f z)⁻¹ :=
  (hf.hasStrictDerivAt.to_local_left_inverse hd h.2).hasDerivAt.deriv

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k n : ℕ}
    {F : AlgebraicFamily s d k} {A : CurveChart s} {m : ℕ}
    {η : F.Trivialization (n + 1)} {b : ℝ}

/-- Version of (2) and (1) on the fibres with `t = f τ`. The scalar in
the raw measure is obtained from graph tests in every inverse branch
at the given point. `b` is a fixed convention for the potential. -/
@[expose] def BaseChangeEstimate (A : CurveChart s) (m : ℕ)
    (η : F.Trivialization (n + 1)) (f : ℂ → ℂ) (b : ℝ) : Prop :=
  ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
    ∀ τ : ℂ, 0 < ‖τ‖ → ‖τ‖ < δ → f τ ≠ 0 ∧ f τ ∈ A.chart.source ∧
    (∃ ρ, InverseAt f ρ τ) ∧
    ∃ (q : ComplexPoint (Localization.Away s)) (ν ντ : Measure (ℂ × Point d)),
      (∀ q', Above A (f τ) q' ↔ q' = q) ∧
      (∀ ν', VolumeAt A η (f τ) q ν' ↔ ν' = ν) ∧
      (∀ ρ, InverseAt f ρ τ → ∀ ν', VolumeIn A η (f τ) q ρ ν' ↔ ν' = ντ) ∧
      ντ = ENNReal.ofReal (‖deriv f τ‖ ^ 2) • ν ∧
      0 < ντ univ ∧ ντ univ < ∞ ∧ projectVolume ντ = projectVolume ν ∧
      IsProbabilityMeasure (projectVolume ντ) ∧ projectVolume ντ (F.fibre q)ᶜ = 0 ∧
      ∀ u : Point d → EReal, ScaledNormalized (F.fibre q) m (b / logLength τ) u →
        (∫⁻ x in F.fibre q, Skoda.exponentialWeight α (u x) ∂projectVolume ντ) ≤ ENNReal.ofReal C

theorem Estimate.baseChange (h : Estimate A m η)
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0) (hb : 0 < b) :
    BaseChangeEstimate A m η f b := by
  obtain ⟨δ, α, C, hδ, hα, hC, he⟩ := h
  obtain ⟨B, hB, hc⟩ := eventual_rescaling hf h0 hn hb
  have ht := (punctured_regular hf h0 hn).1
  have hδ' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖f z‖ < δ :=
    ht.eventually (mem_nhdsWithin_of_mem_nhds (by
      simpa only [Metric.ball, dist_zero_right] using ball_mem_nhds (0 : ℂ) hδ))
  obtain ⟨ε, hε, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp (hc.and hδ')
  refine ⟨ε, α / B, C, hε, div_pos hα hB, hC, ?_⟩
  intro τ hτ hτ'
  obtain ⟨⟨haf, hd, hne, hL, hP, hcomp⟩, hδτ⟩ := hsmall (a := τ)
    ⟨mem_ball_zero_iff.mpr hτ', norm_pos_iff.mp hτ⟩
  obtain ⟨hU, x, ν, hx, hv, hpos, hfin, hp, hs, hu⟩ := he _ (norm_pos_iff.mpr hne) hδτ
  let a := ENNReal.ofReal (‖deriv f τ‖ ^ 2)
  have ha : 0 < a := ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hd) 2)
  have heq : projectVolume (a • ν) = projectVolume ν := by
    unfold projectVolume a
    rw [normalizedMeasure_norm_sq_smul ν hd]
  refine ⟨hne, hU, exists_inverseAt haf hd, x, ν, a • ν, hx, hv, ?_, rfl, ?_, ?_, heq, ?_⟩
  · intro ρ hρ
    have hdρ := hρ.deriv_eq haf hd
    obtain ⟨ν', hv', hν', -⟩ := volumeIn_unique hρ.1 (hdρ ▸ inv_ne_zero hd) hv
    rw [hdρ, inv_inv] at hν'
    exact hν' ▸ hv'
  · rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos ha.ne' hpos.ne'
  · rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  · rw [heq]
    exact ⟨hp, hs, fun _ hnorm =>
      hnorm.integral_le hs hα hP (div_pos hb hL) hcomp hu⟩

/-- Li, §3.2. The estimate holds in every nonconstant holomorphic
parametrization near the marked point, ramified or unramified. -/
theorem theorem_1_3_baseChange (A : CurveChart s) (F : AlgebraicFamily s d k)
    (m : ℕ) (hm : 0 < m)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (F.fibre q)) (η : F.Trivialization (n + 1))
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0) (hb : 0 < b) :
    BaseChangeEstimate A m η f b :=
  (theorem_1_3 A F m hm hs hr hc η).baseChange hf h0 hn hb

end UniformSkoda.Paper
