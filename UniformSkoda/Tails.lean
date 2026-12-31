module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.Regular
public import UniformSkoda.Skoda.MeasurableWeight
import Mathlib.Tactic

/-!
# Poles, atoms and exponential tails

These consequences of (1) are common to the projective and semistable
versions. We retain the singular values in the integral. Finite tails
are obtained only after proving that the pole set has measure zero.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Tails

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {K : Set X} {α C : ℝ} {u : X → EReal}

/-- All poles of a potential with integrable exponential have measure zero. -/
theorem pole_null [BorelSpace X] (hs : MeasurableSet K) (hμ : μ Kᶜ = 0) (hα : 0 < α) (hu : UpperSemicontinuousOn u K)
    (hi : (∫⁻ x in K, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C) :
    μ {x | u x = ⊥} = 0 := by
  have hf := ae_lt_top' (Skoda.aemeasurable_exponentialWeight_restrict hs hu α μ)
    (hi.trans_lt ENNReal.ofReal_lt_top).ne
  have hae : ∀ᵐ x ∂μ, x ∈ K := ae_iff.mpr hμ
  rw [Measure.restrict_eq_self_of_ae_mem hae] at hf
  have hn : ∀ᵐ x ∂μ, u x ≠ ⊥ := by
    filter_upwards [hf] with x hx he
    exact hx.ne (by rw [he, Skoda.exponentialWeight_bot hα])
  simpa only [ne_eq, not_not] using ae_iff.mp hn

/-- Arbitrarily deep finite sublevels have positive measure when a pole
lies in the support of the probability. -/
theorem finite_sublevel_pos (hs : IsClosed K) (hμ : μ Kᶜ = 0) (hu : UpperSemicontinuousOn u K)
    (hn : μ {x | u x = ⊥} = 0) {x : X} (hx : x ∈ μ.support) (hp : u x = ⊥) (B : ℝ) :
    0 < μ {y | y ∈ K ∧ ⊥ < u y ∧ u y < (B : EReal)} := by
  have hf : x ∈ K := Measure.support_subset_of_isClosed hs hμ hx
  have he := hu x hf (B : EReal) (hp.trans_lt (EReal.bot_lt_coe B))
  let U := {y | y ∈ K → u y < (B : EReal)}
  have hU : U ∈ 𝓝 x := eventually_nhdsWithin_iff.mp he
  have ht := (Measure.mem_support_iff_forall x).mp hx U hU
  have hpos : 0 < μ ((U \ Kᶜ) \ {y | u y = ⊥}) := by
    rwa [measure_sdiff_null hn, measure_sdiff_null hμ]
  refine hpos.trans_le (measure_mono ?_)
  rintro y ⟨⟨hy, hy'⟩, hne⟩
  have hm : y ∈ K := not_not.mp hy'
  exact ⟨hm, bot_lt_iff_ne_bot.mpr hne, hy hm⟩

/-- The same exponent controls the distribution of finite values. -/
theorem finite_sublevel_le [BorelSpace X] (hs : MeasurableSet K) (hα : 0 < α) (hu : UpperSemicontinuousOn u K)
    (hi : (∫⁻ x in K, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C)
    (B : ℝ) :
    μ {x | x ∈ K ∧ ⊥ < u x ∧ u x < ((-B : ℝ) : EReal)} ≤
      ENNReal.ofReal (C * Real.exp (-(α * B))) := by
  have hm := Skoda.measurable_indicator_exponentialWeight hs hu α
  rw [Real.exp_neg, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (Real.exp_pos _),
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)))
      (.inl ENNReal.ofReal_ne_top), mul_comm, ← setLIntegral_const]
  rw [← lintegral_indicator hs] at hi
  refine le_trans (setLIntegral_mono hm ?_) ((setLIntegral_le_lintegral _ _).trans hi)
  intro x hx
  rw [indicator_of_mem hx.1]
  have he : ENNReal.ofReal (Real.exp (α * B)) =
      Skoda.exponentialWeight α ((-B : ℝ) : EReal) := by
    rw [Skoda.exponentialWeight_coe, neg_mul_neg]
  rw [he]
  apply EReal.exp_monotone
  rw [EReal.coe_neg, EReal.neg_mul, EReal.neg_mul, EReal.neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left hx.2.2.le (EReal.coe_nonneg.mpr hα.le)

/-- Positive sets can be split by a neighbourhood of a support point
of the restricted measure. -/
theorem noAtoms [OpensMeasurableSpace X] [SecondCountableTopology X] [Measure.OuterRegular μ]
    (hsingle : ∀ x, μ {x} = 0) : NoAtoms μ := by
  apply NoAtoms.mk'
  intro A _ hA
  have hres : μ.restrict A ≠ 0 := by
    rw [← Measure.measure_univ_pos, Measure.restrict_apply_univ]
    exact hA
  obtain ⟨x, hx⟩ := Measure.nonempty_support hres
  obtain ⟨U, hxU, hu, hlu⟩ :=
    Set.exists_isOpen_lt_of_lt {x} (μ A) ((hsingle x).trans_lt hA)
  have hp := (Measure.mem_support_iff_forall _).mp hx U
    (hu.mem_nhds (singleton_subset_iff.mp hxU))
  rw [Measure.restrict_apply hu.measurableSet] at hp
  exact ⟨U ∩ A, inter_subset_right, hp, (measure_mono inter_subset_left).trans_lt hlu⟩

end UniformSkoda.Tails
