module

public import UniformSkoda.Paper.Estimate
import UniformSkoda.Reduction.Analytic

/-!
# Change of base parameter in the relative volume

For Li §3.2, use the very same algebraic form and replace the local
coordinate `t` by a holomorphic function `ρ(t)`. Tests on graphs in the
new coordinate determine the same probability measure. The raw volume
changes by the inverse square of the modulus of the derivative.
-/

public section
noncomputable section

open Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Paper

variable {p q d n : ℕ} {f : Ambient p q → ℂ × Point d} {w : Ambient p q}
    {V : Set (Ambient p q)} {g : Ambient p q → ℂ} {ρ : ℂ → ℂ} {t : ℂ}
    {ν : Measure (ℂ × Point d)}

theorem ProjectiveParam.analyticAt_fst (h : ProjectiveParam f w) :
    AnalyticAt ℂ (Prod.fst ∘ f) w := by
  obtain ⟨_, i, _, ha, _⟩ := h
  have h' := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticAt
    ((directAffine i ∘ f) w)).comp ha
  convert h' using 1
  ext z
  simp [directAffine]

/-- Chain rule for the vertical derivative of the base function. -/
theorem ProjectiveParam.basePartial_comp (h : ProjectiveParam f w)
    (hρ : DifferentiableAt ℂ ρ (f w).1) :
    basePartial (ρ ∘ Prod.fst) f w = deriv ρ (f w).1 * basePartial Prod.fst f w := by
  let L (z : ℂ) : Ambient p q := (Function.update w.1 none z, w.2)
  let b := Prod.fst ∘ f ∘ L
  have hL : L (w.1 none) = w := Prod.ext (Function.update_eq_self _ _) rfl
  have hb : b (w.1 none) = (f w).1 := by simp [b, hL]
  have hd : DifferentiableAt ℂ L (w.1 none) := by
    unfold L
    exact (differentiableAt_pi.mpr fun i => by cases i <;> simp).prodMk
      (differentiableAt_const _)
  have hc : DifferentiableAt ℂ b (w.1 none) :=
    DifferentiableAt.comp (f := L) (g := Prod.fst ∘ f) _ (by rw [hL]; exact h.analyticAt_fst.differentiableAt :
      DifferentiableAt ℂ (Prod.fst ∘ f) (L (w.1 none))) hd
  change deriv (ρ ∘ b) (w.1 none) = deriv ρ (f w).1 * deriv b (w.1 none)
  rw [deriv_comp _ (hb ▸ hρ : DifferentiableAt ℂ ρ (b (w.1 none))) hc, hb]

/-- The new fibre formula uses the derivative of `ρ ∘ Prod.fst`, including
the base coordinate in the implicit equation of each graph. -/
theorem graphDensity_parameter (hρ : AnalyticAt ℂ ρ t) (hd : deriv ρ t ≠ 0)
    (hparam : ∀ w ∈ V, ProjectiveParam f w)
    (hl : ∀ w ∈ V, ρ (f w).1 = ρ t → (f w).1 = t) :
    GraphDensityAt (ENNReal.ofReal (‖(deriv ρ t)⁻¹‖ ^ 2) • ν)
        (ρ ∘ Prod.fst) (ρ t) f V g ↔
      GraphDensityAt ν Prod.fst t f V g := by
  have hcompare {U : Set (LogSpace p q)} {σ : LogSpace p q → Ambient p q}
      (hm : MapsTo σ U V) (hs : ∀ z ∈ U, (f (σ z)).1 = t) (z) (hz : z ∈ U) :
      basePartial (ρ ∘ Prod.fst) f (σ z) =
        deriv ρ t * basePartial Prod.fst f (σ z) := by
    rw [(hparam _ (hm hz)).basePartial_comp (by rw [hs z hz]; exact hρ.differentiableAt), hs z hz]
  let c := ENNReal.ofReal (‖(deriv ρ t)⁻¹‖ ^ 2)
  have heq {U : Set (LogSpace p q)} {σ : LogSpace p q → Ambient p q} (ho : IsOpen U)
      (hm : MapsTo σ U V) (hs : ∀ z ∈ U, (f (σ z)).1 = t) (H : ℂ × Point d → ℝ≥0∞) :
      (∫⁻ z in U, ENNReal.ofReal (‖g (σ z) / basePartial (ρ ∘ Prod.fst) f (σ z)‖ ^ 2) *
        H (f (σ z))) =
      c * ∫⁻ z in U, ENNReal.ofReal (‖g (σ z) / basePartial Prod.fst f (σ z)‖ ^ 2) *
        H (f (σ z)) := by
    rw [← lintegral_const_mul' _ _ (show c ≠ ∞ from ENNReal.ofReal_ne_top)]
    apply setLIntegral_congr_fun ho.measurableSet
    intro z hz
    dsimp [c]
    rw [hcompare hm hs z hz, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
      ← mul_pow, ← norm_mul]
    congr 4
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  constructor
  · intro h U ho σ hσ hm hp hs hn H hH
    have h' := h U ho σ hσ hm hp (fun z hz => congrArg ρ (hs z hz))
      (fun z hz => by rw [hcompare hm hs z hz]; exact mul_ne_zero hd (hn z hz)) H hH
    rw [setLIntegral_smul_measure, heq ho hm hs] at h'
    have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr (inv_ne_zero hd)) 2)).ne'
    have hc' : c ≠ ∞ := ENNReal.ofReal_ne_top
    change c * _ = c * _ at h'
    have he := congrArg (c⁻¹ * ·) h'
    simpa only [ENNReal.inv_mul_cancel_left hc hc'] using he
  · intro h U ho σ hσ hm hp hs hn H hH
    have ht : ∀ z ∈ U, (f (σ z)).1 = t := fun z hz => hl _ (hm hz) (hs z hz)
    have hn' : ∀ z ∈ U, basePartial Prod.fst f (σ z) ≠ 0 := by
      intro z hz
      have hnz := hn z hz
      rw [hcompare hm ht z hz] at hnz
      exact right_ne_zero_of_mul hnz
    rw [setLIntegral_smul_measure, heq ho hm ht, h U ho σ hσ hm hp ht hn' H hH]
    rfl

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R}
    {k : ℕ} {F : AlgebraicFamily s d k}
    {A : CurveChart s} {η : F.Trivialization (n + 1)}
    {x : ComplexPoint (Localization.Away s)}

/-- Relative volume for the coordinate `ρ`. The restriction on the graph
domain only excludes points on other fibres with the same new parameter.
Every sufficiently small neighbourhood of the given fibre satisfies it. -/
@[expose] def VolumeIn (A : CurveChart s) {F : AlgebraicFamily s d k}
    (η : F.Trivialization (n + 1)) (t : ℂ) (x : ComplexPoint (Localization.Away s))
    (ρ : ℂ → ℂ) (ν : Measure (ℂ × Point d)) : Prop :=
  ν ({t} ×ˢ F.fibre x)ᶜ = 0 ∧
  ∀ {a b : ℕ} (h : a + b + 1 = n + 1) (f : Ambient a b → ℂ × Point d)
    (V : Set (Ambient a b)) (g : Ambient a b → ℂ),
    IsOpen V → InjOn f V → (∀ w ∈ V, f w ∈ Punctured A F ∧
      ProjectiveParam f w ∧ HasCoefficient A η h f w (g w)) →
    (∀ w ∈ V, ρ (f w).1 = ρ t → (f w).1 = t) →
    GraphDensityAt ν (ρ ∘ Prod.fst) (ρ t) f V g

/-- Shrinking the original ambient chart about the tested graph does not
change its integral. This takes care of functions `ρ` with several sheets. -/
theorem volumeIn_smul_iff (hρ : AnalyticAt ℂ ρ t) (hd : deriv ρ t ≠ 0) :
    VolumeIn A η t x ρ (ENNReal.ofReal (‖(deriv ρ t)⁻¹‖ ^ 2) • ν) ↔ VolumeAt A η t x ν := by
  constructor
  · rintro ⟨hn, hv⟩
    have h₀ := (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr (inv_ne_zero hd)) 2)).ne'
    rw [smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right h₀] at hn
    refine ⟨hn, ?_⟩
    intro a b dim j W G ho hi htest
    obtain ⟨e, he, heρ, -⟩ := analytic_parameter hρ hd
    let D := W ∩ (Prod.fst ∘ j) ⁻¹' e.source
    have Dsub : D ⊆ W := inter_subset_left
    have oD : IsOpen D := by
      refine isOpen_iff_mem_nhds.mpr fun w hw => inter_mem (ho.mem_nhds hw.1) ?_
      exact (htest w hw.1).2.1.analyticAt_fst.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds hw.2)
    have hu : ∀ w ∈ D, ρ (j w).1 = ρ t → (j w).1 = t := by
      intro w hw heq
      exact e.injOn hw.2 he (by rw [heρ]; exact heq)
    have h := (graphDensity_parameter hρ hd (fun w hw => (htest w (Dsub hw)).2.1) hu).mp
      (hv dim j D G oD (hi.mono Dsub) (fun w hw => htest w (Dsub hw)) hu)
    intro U hU σ hσ hm hp hs
    apply h U hU σ hσ _ hp hs
    exact fun z hz => ⟨hm hz, show (j (σ z)).1 ∈ e.source from (hs z hz).symm ▸ he⟩
  · rintro ⟨hn, hv⟩
    refine ⟨by rw [smul_apply, hn, smul_zero], ?_⟩
    intro a b dim j W G ho hi htest hu
    exact (graphDensity_parameter hρ hd (fun w hw => (htest w hw).2.1) hu).mpr
      (hv dim j W G ho hi htest)

/-- The change of variable follows from the graph tests in both directions. -/
theorem volumeIn_iff (hρ : AnalyticAt ℂ ρ t) (hd : deriv ρ t ≠ 0) :
    VolumeIn A η t x ρ ν ↔
      VolumeAt A η t x (ENNReal.ofReal (‖deriv ρ t‖ ^ 2) • ν) := by
  rw [← volumeIn_smul_iff hρ hd, smul_smul, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← mul_pow, ← norm_mul, inv_mul_cancel₀ hd, norm_one, one_pow, ENNReal.ofReal_one, one_smul]

/-- Existence and uniqueness, and the exact invariance of (2) under
a change of local base parameter. -/
theorem volumeIn_unique (hρ : AnalyticAt ℂ ρ t) (hd : deriv ρ t ≠ 0)
    (h : ∀ ν', VolumeAt A η t x ν' ↔ ν' = ν) :
    ∃ νρ, (∀ ν', VolumeIn A η t x ρ ν' ↔ ν' = νρ) ∧
      νρ = ENNReal.ofReal (‖(deriv ρ t)⁻¹‖ ^ 2) • ν ∧ projectVolume νρ = projectVolume ν := by
  refine ⟨_, ?_, rfl, ?_⟩
  · intro ν'
    rw [volumeIn_iff hρ hd, h]
    constructor
    · intro he
      rw [← he, smul_smul, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow,
        ← norm_mul, inv_mul_cancel₀ hd, norm_one, one_pow, ENNReal.ofReal_one, one_smul]
    · intro he
      rw [he, smul_smul, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow,
        ← norm_mul, mul_inv_cancel₀ hd, norm_one, one_pow, ENNReal.ofReal_one, one_smul]
  · rw [projectVolume, normalizedMeasure_norm_sq_smul ν (inv_ne_zero hd)]
    rfl

end UniformSkoda.Paper
