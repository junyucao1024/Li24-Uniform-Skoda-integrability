module

public import UniformSkoda.WeightedCoefficient
public import UniformSkoda.WeightedComponents
public import UniformSkoda.WeightedModel
import UniformSkoda.Coordinates

/-!
# From the divisor of the top form to Li (4)

Li, §3.1. We start with the Cartesian coordinate description of the
volume of a fibre form, allowing poles along the central fibre. The
integral shift is chosen globally as the least component order. We prove
the mass estimate for the shifted form and invariance of the probability
measure. The logarithmic exponent is the maximal dimension defined by
intersections of components with minimal order.
-/

public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped Topology ENNReal

namespace UniformSkoda

variable {X I : Type*} [MeasurableSpace X]

/-- Fibre volumes of the form obtained by multiplying the given total
form by `t ^ (-k)`. -/
@[expose] def shiftedVolume (vol : ℂ → Measure X) (k : ℤ) (t : ℂ) : Measure X :=
  ENNReal.ofReal (‖t ^ (-k)‖ ^ 2) • vol t

theorem normalizedMeasure_shiftedVolume (vol : ℂ → Measure X) (k : ℤ)
    {t : ℂ} (ht : t ≠ 0) :
    normalizedMeasure (shiftedVolume vol k t) = normalizedMeasure (vol t) :=
  normalizedMeasure_norm_sq_smul _ (zpow_ne_zero _ ht)

variable [TopologicalSpace X]

namespace Chart

/-- The integral in independent fibre coordinates, directly in the
chart. The total space need not have a measurable structure. -/
@[expose] def fibreIntegral (c : Chart X) (g : Ambient c.p c.q → ℂ) (t : ℂ)
    (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z in independentBox c.p c.q (c.length t),
    ENNReal.ofReal (‖fibreCoefficient c.a g t z‖ ^ 2) *
      f (c.map (cartesianFibre (t / c.a) z))

omit [MeasurableSpace X] in
/-- Exact change of variables on a chart, with the form multiplied by
an arbitrary integral power of the base parameter. -/
theorem fibreIntegral_shift (c : Chart X) {g φ : Ambient c.p c.q → ℂ}
    {n : Option (Fin c.p) → ℤ} (hg : HasOrders g φ n) (k : ℤ)
    {t : ℂ} (ht : t ≠ 0) (f : X → ℝ≥0∞) :
    ENNReal.ofReal (‖t ^ (-k)‖ ^ 2) * c.fibreIntegral g t f =
      ∫⁻ z in innerBox c.p c.q (c.length t),
        ENNReal.ofReal (‖c.a ^ (-k) * φ (logParam (t / c.a) z) / c.a‖ ^ 2) *
          logWeight (c.length t) (fun i => ((n i - k : ℤ) : ℝ)) z * f (c.lift t z) := by
  rw [fibreIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hs := div_ne_zero ht c.a_ne
  have hpolar := lintegral_logParam_innerBox hs (fun i => ((n i - k : ℤ) : ℝ))
    (fun w : Ambient c.p c.q => ENNReal.ofReal (‖c.a ^ (-k) * φ w / c.a‖ ^ 2) * f (c.map w))
  refine Eq.trans ?_ (hpolar.symm.trans ?_)
  · refine setLIntegral_congr_fun (measurableSet_independentBox _ _ _) ?_
    intro z hz
    rw [c.independentBox_eq ht] at hz
    dsimp only
    rw [← mul_assoc, hg.density_shift c.a_ne ht k hz.1 (c.coreDomain_subset hz.2)]
    ac_rfl
  · apply lintegral_congr
    intro z
    unfold length lift
    ac_rfl

/-- The local coordinate definition of the volume of the fibre form on
the core. We take Lebesgue volume in the independent complex coordinates.
Any fixed dimension factor cancels under normalization. -/
@[expose] def InducesVolume (c : Chart X) (M : Model X) (vol : ℂ → Measure X)
    (g : Ambient c.p c.q → ℂ) : Prop :=
  ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ f : X → ℝ≥0∞, Measurable f →
    (∫⁻ x in M.fibre t ∩ c.core, f x ∂vol t) = c.fibreIntegral g t f

/-- The local density after an arbitrary integral shift of the divisor. -/
theorem InducesVolume.shift {c : Chart X} {M : Model X} {vol : ℂ → Measure X}
    {g φ : Ambient c.p c.q → ℂ} {n : Option (Fin c.p) → ℤ}
    (hv : c.InducesVolume M vol g) (hg : HasOrders g φ n) (k : ℤ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x in M.fibre t ∩ c.core, f x ∂shiftedVolume vol k t) =
        ∫⁻ z in innerBox c.p c.q (c.length t),
          ENNReal.ofReal (‖c.a ^ (-k) * φ (logParam (t / c.a) z) / c.a‖ ^ 2) *
            logWeight (c.length t) (fun i => ((n i - k : ℤ) : ℝ)) z * f (c.lift t z) := by
  filter_upwards [hv, self_mem_nhdsWithin] with t h ht
  intro f hf
  rw [shiftedVolume, setLIntegral_smul_measure, smul_eq_mul, h f hf]
  exact c.fibreIntegral_shift hg k ht f

end Chart

variable [Fintype I] [Nonempty I]

/-- Least vanishing order of the original top form, possibly negative. -/
@[expose] def minOrder (n : I → ℤ) : ℤ := Finset.univ.inf' Finset.univ_nonempty n

/-- The orders of the form after removing the common power of `t`. -/
@[expose] def normalizedOrders (n : I → ℤ) (i : I) : ℝ := ((n i - minOrder n : ℤ) : ℝ)

theorem normalizedOrders_nonneg (n : I → ℤ) (i : I) : 0 ≤ normalizedOrders n i := by
  have h : minOrder n ≤ n i := Finset.inf'_le n (Finset.mem_univ i)
  unfold normalizedOrders
  exact_mod_cast sub_nonneg.mpr h

theorem normalizedOrders_zero (n : I → ℤ) : ∃ i, normalizedOrders n i = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty n
  exact ⟨i, by simp [normalizedOrders, minOrder, hi]⟩

namespace Model.Components

variable {M : Model X}

/-- A volume described by a meromorphic top form with divisor along the
central fibre. Here `g` is the coefficient of the original form and `φ`
is its nonvanishing factor in the coordinate chart. This definition is
an intermediate local description in §3.1. -/
@[expose] def CanonicalVolume (D : M.Components I) (vol : ℂ → Measure X)
    (n : I → ℤ) : Prop :=
  (∀ᶠ t in 𝓝[≠] (0 : ℂ), vol t (M.fibre t)ᶜ = 0) ∧
  ∀ c ∈ M.atlas, ∃ g φ : Ambient c.p c.q → ℂ,
    ContinuousOn φ (ball 0 1) ∧ (∀ w ∈ ball 0 1, φ w ≠ 0) ∧
    HasOrders g φ (fun j => n (D.label c j)) ∧ c.InducesVolume M vol g

namespace CanonicalVolume

variable {D : M.Components I} {vol : ℂ → Measure X} {n : I → ℤ}

/-- The global shift gives a single system of nonnegative orders for
all the local volume expressions. -/
theorem monomial (hv : D.CanonicalVolume vol n) :
    M.MonomialVolume (shiftedVolume vol (minOrder n))
      (D.weights (normalizedOrders n)) := by
  constructor
  · filter_upwards [hv.1] with t ht
    rw [shiftedVolume, smul_apply, ht, smul_zero]
  intro c hc
  obtain ⟨g, φ, hφ, hn, hg, he⟩ := hv.2 c hc
  refine ⟨fun w => c.a ^ (-minOrder n) * φ w / c.a,
    (hφ.const_mul _).div_const _, ?_, he.shift hg (minOrder n)⟩
  exact fun _ hw => div_ne_zero
    (mul_ne_zero (zpow_ne_zero _ c.a_ne) (hn _ hw)) c.a_ne

/-- The normalization denominator for the shifted form grows like
`|log |t|| ^ m` with the exponent of the minimal-order strata. -/
theorem mass_bounds (hv : D.CanonicalVolume vol n) :
    let m := D.exponent (normalizedOrders n)
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal (b * logLength t ^ m) ≤ shiftedVolume vol (minOrder n) t univ ∧
      shiftedVolume vol (minOrder n) t univ ≤ ENNReal.ofReal (B * logLength t ^ m) :=
  hv.monomial.mass_bounds (D.orders (normalizedOrders_nonneg n))
    (D.maximal_chart (normalizedOrders_zero n))

/-- Formula (2) for the original, unshifted form is a probability
measure supported on the corresponding smooth fibre. -/
theorem probability (hv : D.CanonicalVolume vol n) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsProbabilityMeasure (normalizedMeasure (vol t)) ∧
      normalizedMeasure (vol t) (M.fibre t)ᶜ = 0 := by
  have h := hv.monomial.probability (D.orders (normalizedOrders_nonneg n))
    (D.maximal_chart (normalizedOrders_zero n))
  filter_upwards [h, self_mem_nhdsWithin] with t h ht
  rwa [normalizedMeasure_shiftedVolume _ _ ht] at h

/-- The normalized measure of the original form satisfies Li (4). -/
theorem classUpper (hv : D.CanonicalVolume vol n) :
    M.ClassUpper (fun t => normalizedMeasure (vol t)) (D.exponent (normalizedOrders n))
      (D.weights (normalizedOrders n)) := by
  intro c hc
  obtain ⟨C, hC, h⟩ := hv.monomial.classUpper (D.orders (normalizedOrders_nonneg n))
    (D.maximal_chart (normalizedOrders_zero n)) c hc
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with t h ht
  rwa [normalizedMeasure_shiftedVolume _ _ ht] at h

end CanonicalVolume

end Model.Components

end UniformSkoda
