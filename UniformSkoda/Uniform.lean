module

public import UniformSkoda.Scales
public import UniformSkoda.Weighted
public import UniformSkoda.WeightedComponents
import UniformSkoda.Skoda.MeasurableWeight

/-!
# Uniform Skoda integrability for a normal crossings family

Li, Theorem 2.9. We first use just the two local numerical consequences of
the intersection formula for the exponent. A finite cover fixes a common
exponent. No normalization of the measures is used.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

/-- The exponential is increasing in its exponent at a nonpositive
potential, including at a pole. -/
theorem weight_le_of_nonpos {a b : ℝ} (hab : a ≤ b) {x : EReal} (hx : x ≤ 0) :
    Skoda.exponentialWeight a x ≤ Skoda.exponentialWeight b x :=
  EReal.exp_monotone (EReal.mul_le_mul_of_nonpos_right
    (EReal.coe_le_coe_iff.mpr (neg_le_neg hab)) hx)

namespace Model

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {M : Model X} {μ : ℂ → Measure X} {m : ℕ}
  {a : (c : Chart X) → Option (Fin c.p) → ℝ}

private theorem cancel_log {L T B C : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (ht : T ≤ 2 * L)
    (hB : 0 < B) (hC : 0 < C) (m : ℕ) :
    ENNReal.ofReal (C / L ^ m) * ENNReal.ofReal (B * T ^ m) ≤
      ENNReal.ofReal (C * B * 2 ^ m) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C / L ^ m * (B * (2 * L) ^ m) := by gcongr
    _ = _ := by rw [mul_pow]; field_simp

/-- Li, §2.6 on one fixed chart. The integral is localized by zero
extension since the potential need only be upper semicontinuous on its
own fibre. -/
theorem uniform_core (ha : M.Orders m a) (hμ : M.ClassUpper μ m a)
    {c : Chart X} (hc : c ∈ M.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, M.Normalized t u →
      ∀ β ≤ α, (∫⁻ x in M.fibre t ∩ c.core, Skoda.exponentialWeight β (u x) ∂μ t) ≤
        ENNReal.ofReal A := by
  obtain ⟨α, A, hα, hA, hbox⟩ := M.uniform_boxes hc
  obtain ⟨B, hB, hw⟩ := weighted_innerBox c.q m (a c) (ha c hc).1 (ha c hc).2 A hA
  obtain ⟨C, hC, hi⟩ := hμ c hc
  refine ⟨α, C * B * 2 ^ m, hα, by positivity, ?_⟩
  filter_upwards [hbox, hi, c.eventually_length 1, tendsto_logLength.eventually
    (eventually_gt_atTop 0)] with t ht h ht' hL
  intro u hu β hβ
  let f := fun x => Skoda.exponentialWeight α (u x)
  have hfib : MeasurableSet (M.fibre t) := M.continuous.measurable (measurableSet_singleton _)
  have hset := hfib.inter c.isCompact_core.measurableSet
  have hfm := Skoda.measurable_indicator_exponentialWeight hfib hu.1 α
  calc
    _ ≤ ∫⁻ x in M.fibre t ∩ c.core, f x ∂μ t :=
      setLIntegral_mono' hset fun _ hx => weight_le_of_nonpos hβ (hu.nonpos hx.1)
    _ = ∫⁻ x in M.fibre t ∩ c.core, (M.fibre t).indicator f x ∂μ t :=
      (Skoda.lintegral_indicator_exponentialWeight_eq hset inter_subset_left α (μ t)).symm
    _ ≤ _ := h _ hfm
    _ ≤ ENNReal.ofReal (C / logLength t ^ m) * ENNReal.ofReal (B * c.length t ^ m) := by
      apply mul_le_mul_right
      apply hw _ ht'.1
      intro r hr
      exact (lintegral_mono fun _ => indicator_le_self _ f _).trans (ht u hu r hr).2
    _ ≤ _ := cancel_log hL (zero_le_one.trans ht'.1) ht'.2.2 hB hC m

omit [T2Space X] [BorelSpace X] in
/-- A common exponent and a total bound for any fixed finite collection of
charts. Shrinking the exponent is justified on the whole fibre. -/
theorem uniform_union_of_core {P : ℂ → (X → EReal) → Prop}
    (hcore : ∀ c ∈ M.atlas,
      ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, P t u →
        ∀ β ≤ α, (∫⁻ x in M.fibre t ∩ c.core, Skoda.exponentialWeight β (u x) ∂μ t) ≤
          ENNReal.ofReal A)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ M.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, P t u →
      ∀ β ≤ α, (∫⁻ x in M.fibre t ∩ ⋃ c ∈ s, c.core, Skoda.exponentialWeight β (u x) ∂μ t) ≤
        ENNReal.ofReal A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, 1, zero_lt_one, zero_lt_one, .of_forall fun t u _ β _ => ?_⟩
    simp
  | @insert c s _ ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨α, A, hα, hA, h⟩ := hcore c hs.1
    obtain ⟨γ, B, hγ, hB, h'⟩ := ih hs.2
    refine ⟨min α γ, A + B, lt_min hα hγ, add_pos hA hB, ?_⟩
    filter_upwards [h, h'] with t ht ht'
    intro u hu β hβ
    rw [Finset.set_biUnion_insert, inter_union_distrib_left, ENNReal.ofReal_add hA.le hB.le]
    exact (lintegral_union_le _ _ _).trans (add_le_add
      (ht u hu β (le_min_iff.mp hβ).1) (ht' u hu β (le_min_iff.mp hβ).2))

/-- A common exponent and a total bound for any fixed finite collection of
charts. Shrinking the exponent is justified on the whole fibre. -/
theorem uniform_union (ha : M.Orders m a) (hμ : M.ClassUpper μ m a)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ M.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, M.Normalized t u →
      ∀ β ≤ α, (∫⁻ x in M.fibre t ∩ ⋃ c ∈ s, c.core, Skoda.exponentialWeight β (u x) ∂μ t) ≤
        ENNReal.ofReal A :=
  uniform_union_of_core (fun _ hc => M.uniform_core ha hμ hc) s hs

/-- Uniform integrability for local weights satisfying the order and
zero-count conditions. All constants precede the base point and the PSH
potential. -/
theorem uniformSkoda_of_orders (ha : M.Orders m a) (hμ : M.ClassUpper μ m a) :
    M.HasSkodaEstimate μ := by
  obtain ⟨s, hs, hcov⟩ := M.finite_cover
  obtain ⟨α, A, hα, hA, h⟩ := M.uniform_union ha hμ s hs
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (h.and hcov))
  refine ⟨δ, α, A, hδ, hα, hA, ?_⟩
  intro t hpos ht u hu
  obtain ⟨hb, hsub⟩ := hd (y := t) (by rwa [dist_zero_right]) (norm_pos_iff.mp hpos)
  exact (lintegral_mono_set (subset_inter (Subset.refl _) hsub)).trans (hb u hu α le_rfl)

end Model

/-- Yang Li, Theorem 2.9, Analysis & PDE 17 (2024), 2247–2256. The central components
determine the exponent by their nonempty zero-weight intersections.
The measure hypothesis is (4) in independent Cartesian coordinates.
The proof even works when no weight vanishes. -/
theorem theorem_2_9 {X I : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [Fintype I]
    {M : Model X} (D : M.Components I) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (_hz : ∃ i, a i = 0) (μ : ℂ → Measure X)
    (hμ : ∀ c ∈ M.atlas, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in M.fibre t ∩ c.core, f x ∂μ t) ≤
          ENNReal.ofReal (C / logLength t ^ D.exponent a) *
            ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ cartesianFibre (t / c.a) z ∈ c.coreDomain},
              independentWeight (t / c.a) (D.weights a c) z * polarDensity z *
                f (c.map (cartesianFibre (t / c.a) z))) :
    M.HasSkodaEstimate μ :=
  M.uniformSkoda_of_orders (D.orders ha) ((M.classUpper_iff_cartesian _ _ _).mpr hμ)

end UniformSkoda
