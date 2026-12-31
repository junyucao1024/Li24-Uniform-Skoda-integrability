module

public import UniformSkoda.Fibre
import UniformSkoda.TransportPsh

/-!
# Varying the scale of a Fubini–Study potential

Li, §1 and §3.2. After changing the parameter, the factor multiplying the
fixed local potential can vary with the fibre. Positive rescaling works
also at poles. A uniform upper bound for the ratio of two factors gives
a uniform choice of exponent.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace UniformSkoda

theorem CircleSubmeanOn.pos_mul {φ : ℂ → EReal} {U : Set ℂ}
    (hφ : CircleSubmeanOn φ U) {r : ℝ} (hr : 0 < r) :
    CircleSubmeanOn (fun z => (r : EReal) * φ z) U := by
  intro c s hs hU C hC
  have h := hφ c s hs hU (C / r) (fun z hz => scaled_upper hr (hC z hz))
  simp only [scaled_deficit hr]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm (ENNReal.ofReal _)]
  exact mul_le_mul_right h _

/-- Positive multiplication preserves a zero supremum, even in the absence
of a point at which the supremum is attained. -/
theorem sSup_pos_mul_zero {X : Type*} {K : Set X} {u : X → EReal}
    (hs : sSup (u '' K) = 0) {r : ℝ} (hr : 0 < r) :
    sSup ((fun x => (r : EReal) * u x) '' K) = 0 := by
  let v := fun x => (r : EReal) * u x
  have hle : ∀ x ∈ K, u x ≤ 0 :=
    fun x hx => (le_sSup (mem_image_of_mem _ hx)).trans_eq hs
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨x, hx, rfl⟩
    exact (mul_le_mul_of_nonneg_left (hle x hx) (EReal.coe_nonneg.mpr hr.le)).trans_eq
      (mul_zero _)
  · have hi : 0 ≤ ((r⁻¹ : ℝ) : EReal) * sSup (v '' K) := by
      rw [← hs]
      apply sSup_le
      rintro _ ⟨x, hx, rfl⟩
      have h := mul_le_mul_of_nonneg_left (le_sSup (mem_image_of_mem v hx))
        (EReal.coe_nonneg.mpr (inv_pos.mpr hr).le)
      simpa only [v, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one,
        one_mul] using h
    have h := mul_le_mul_of_nonneg_left hi (EReal.coe_nonneg.mpr hr.le)
    simpa only [v, mul_zero, ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hr.ne',
      EReal.coe_one, one_mul] using h

namespace Reduction.Projective

variable {d m : ℕ} {t : ℂ} {K : Set (Point d)} {u : Point d → EReal} {b : ℝ}

/-- A normalized singular potential with local correction
`b * fsPotential m`. The usual scale in (1) is `1 / logLength t`. -/
@[expose] def ScaledNormalized (K : Set (Point d)) (m : ℕ) (b : ℝ)
    (u : Point d → EReal) : Prop :=
  UpperSemicontinuousOn u K ∧ sSup (u '' K) = 0 ∧
    ∀ U : Set ℂ, IsOpen U → ∀ g : ℂ → Point d, MapsTo g U K →
      ∀ v : ℂ → Vec d, DifferentiableOn ℂ v U →
        (∀ z ∈ U, ∃ h : v z ≠ 0, Projectivization.mk ℂ (v z) h = g z) →
        ∀ i, (∀ z ∈ U, v z i = 1) →
          CircleSubmeanOn (fun z => u (g z) +
            ((b * fsPotential m (v z) : ℝ) : EReal)) U

theorem normalized_iff_scaled :
    Normalized K m t u ↔ ScaledNormalized K m (logLength t)⁻¹ u := by
  simp only [Normalized, ScaledNormalized, inv_mul_eq_div]

theorem ScaledNormalized.scale (hu : ScaledNormalized K m b u)
    {r : ℝ} (hr : 0 < r) :
    ScaledNormalized K m (r * b) (fun x => (r : EReal) * u x) := by
  refine ⟨upperSemicontinuousOn_pos_mul hu.1 hr, sSup_pos_mul_zero hu.2.1 hr, ?_⟩
  intro U hU g hg v hv hmk i hi
  have h := (hu.2.2 U hU g hg v hv hmk i hi).pos_mul hr
  simpa only [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hr.le)
    (EReal.coe_ne_top _), ← EReal.coe_mul, mul_assoc] using h

/-- Transfer the Skoda inequality to any positive coefficient bounded
by `B / logLength t`, with exponent divided by `B`. -/
theorem ScaledNormalized.integral_le {μ : Measure (Point d)}
    (hs : μ Kᶜ = 0) {α C B : ℝ} (hα : 0 < α)
    (ht : 0 < logLength t) (hb : 0 < b) (hb' : b * logLength t ≤ B)
    (h : ∀ w : Point d → EReal, Normalized K m t w →
      (∫⁻ x in K, Skoda.exponentialWeight α (w x) ∂μ) ≤ ENNReal.ofReal C)
    (hu : ScaledNormalized K m b u) :
    (∫⁻ x in K, Skoda.exponentialWeight (α / B) (u x) ∂μ) ≤ ENNReal.ofReal C := by
  let r := (b * logLength t)⁻¹
  have hr : 0 < r := inv_pos.mpr (mul_pos hb ht)
  have he : r * b = (logLength t)⁻¹ := by
    unfold r
    field_simp
  have hw := hu.scale hr
  rw [he, ← normalized_iff_scaled] at hw
  have hae : ∀ᵐ x ∂μ, x ∈ K := ae_iff.mpr hs
  refine le_trans ?_ (h _ hw)
  rw [Measure.restrict_eq_self_of_ae_mem hae]
  apply lintegral_mono_ae
  filter_upwards [hae] with x hx
  have hu0 : u x ≤ 0 := (le_sSup (mem_image_of_mem _ hx)).trans_eq hu.2.1
  have hle : α / B ≤ r * α := by
    rw [div_eq_mul_inv, mul_comm r]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hb ht) hb') hα.le
  refine le_trans ?_ (show Skoda.exponentialWeight (r * α) (u x) ≤ _ from ?_)
  · apply EReal.exp_monotone
    rw [EReal.coe_neg, EReal.coe_neg, EReal.neg_mul, EReal.neg_mul, ← mul_neg,
      ← mul_neg]
    exact mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr hle) (EReal.neg_nonneg.mpr hu0)
  · simpa using exponentialWeight_le_scaled hr hα (show |(0 : ℝ)| ≤ 0 by simp)
      (show |(0 : ℝ)| ≤ 0 by simp) (u x)

end Reduction.Projective
end UniformSkoda
