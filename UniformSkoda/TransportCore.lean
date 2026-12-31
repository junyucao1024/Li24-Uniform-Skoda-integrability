module

public import UniformSkoda.Transport
public import UniformSkoda.WeightedNormalize
import UniformSkoda.Skoda.MeasurableWeight

/-!
# Descent of local volume estimates on images of chart cores

Li, §§2.6 and 3.2. A finite collection of model charts covers all
sufficiently small fibres. The image patches need not be disjoint or
injective. Local bounds relative to the full, unnormalized downstairs
volume yield the normalized estimate by summation and division. The
normalization inequality holds even for zero or infinite total mass.
Positivity and finiteness are separate facts needed to obtain probability
measures.
-/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

/-- A relative integral bound descends through normalization without
dividing by a quantity assumed positive or finite. -/
theorem normalizedMeasure_le_of_relative {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {S : Set Y} {g : Y → ℝ≥0∞} {C : ℝ≥0∞}
    (h : (∫⁻ y in S, g y ∂μ) ≤ C * μ univ) :
    (∫⁻ y in S, g y ∂normalizedMeasure μ) ≤ C := by
  rw [normalizedMeasure, setLIntegral_smul_measure, smul_eq_mul]
  calc
    _ ≤ (μ univ)⁻¹ * (C * μ univ) := mul_le_mul_right h _
    _ = C * ((μ univ)⁻¹ * μ univ) := mul_left_comm _ _ _
    _ ≤ C := (mul_le_mul_right (ENNReal.inv_mul_le_one _) _).trans_eq (mul_one _)

namespace FSFamily

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y]

private theorem core_union_bound (M : Model X) (F : X → Y) (vol : ℂ → Measure Y) (N : ℕ)
    (hcore : ∀ c ∈ M.atlas, ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ v, M.Normalized τ v →
        ∀ h : Y → ℝ≥0∞, Measurable h →
          (∀ x ∈ M.fibre τ, h (F x) ≤ Skoda.exponentialWeight α (v x)) →
          (∫⁻ y in F '' (M.fibre τ ∩ c.core), h y ∂vol (τ ^ N)) ≤
            ENNReal.ofReal C * vol (τ ^ N) univ)
    (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ M.atlas) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ v, M.Normalized τ v →
        ∀ h : Y → ℝ≥0∞, Measurable h →
          (∀ x ∈ M.fibre τ, h (F x) ≤ Skoda.exponentialWeight α (v x)) →
          (∫⁻ y in F '' (M.fibre τ ∩ ⋃ c ∈ s, c.core), h y ∂vol (τ ^ N)) ≤
            ENNReal.ofReal C * vol (τ ^ N) univ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, 1, zero_lt_one, zero_lt_one, .of_forall fun _ _ _ _ _ _ => ?_⟩
    simp
  | @insert c s _ ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨α, C, hα, hC, hc⟩ := hcore c hs.1
    obtain ⟨β, D, hβ, hD, hd⟩ := ih hs.2
    refine ⟨min α β, C + D, lt_min hα hβ, add_pos hC hD, ?_⟩
    filter_upwards [hc, hd] with τ hcτ hdτ
    intro v hv h hm hh
    have hb (γ : ℝ) (hγ : min α β ≤ γ) (x : X) (hx : x ∈ M.fibre τ) :
        h (F x) ≤ Skoda.exponentialWeight γ (v x) :=
      (hh x hx).trans (EReal.exp_monotone (EReal.mul_le_mul_of_nonpos_right
        (EReal.coe_le_coe_iff.mpr (neg_le_neg hγ)) (hv.nonpos hx)))
    rw [Finset.set_biUnion_insert, inter_union_distrib_left, image_union,
      ENNReal.ofReal_add hC.le hD.le, add_mul]
    exact (lintegral_union_le _ _ _).trans (add_le_add
      (hcτ v hv h hm (hb α (min_le_left _ _))) (hdτ v hv h hm (hb β (min_le_right _ _))))

variable [TopologicalSpace Y] [BorelSpace Y]

/-- Descent from bounds on the images of all chart cores. A comparison
potential of logarithmic size is allowed. The fibre map is only required
to be continuous and surjective on the indicated fibres. -/
theorem uniformSkoda_normalized_of_core_with_comparison (A : FSFamily Y) (M : Model X)
    (F : X → Y) (vol : ℂ → Measure Y) {N : ℕ} (hN : 0 < N)
    (hF : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ContinuousOn F (M.fibre τ) ∧
      MapsTo F (M.fibre τ) (A.fibre (τ ^ N)) ∧ SurjOn F (M.fibre τ) (A.fibre (τ ^ N)))
    {ψ : ℂ → X → ℝ} {K : ℝ}
    (hcmp : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), A.Compares M τ F (ψ τ))
    (hψ : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ContinuousOn (ψ τ) (M.fibre τ))
    (hK : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ x ∈ M.fibre τ, |ψ τ x| ≤ K * logLength τ)
    (hcore : ∀ c ∈ M.atlas, ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ v, M.Normalized τ v →
        ∀ h : Y → ℝ≥0∞, Measurable h →
          (∀ x ∈ M.fibre τ, h (F x) ≤ Skoda.exponentialWeight α (v x)) →
          (∫⁻ y in F '' (M.fibre τ ∩ c.core), h y ∂vol (τ ^ N)) ≤
            ENNReal.ofReal C * vol (τ ^ N) univ) :
    A.HasSkodaEstimate (fun t => normalizedMeasure (vol t)) := by
  obtain ⟨s, hs, hcov⟩ := M.finite_cover
  obtain ⟨α, C, hα, hC, hb⟩ := core_union_bound M F vol N hcore s hs
  let D := ENNReal.ofReal (Real.exp (2 * α * K))
  have hD : D ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hfD : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlocal : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ u, A.Normalized (τ ^ N) u →
      (∫⁻ y in A.fibre (τ ^ N), Skoda.exponentialWeight (N * α) (u y)
        ∂normalizedMeasure (vol (τ ^ N))) ≤ ENNReal.ofReal (Real.exp (2 * α * K) * C) := by
    filter_upwards [hF, hcmp, hψ, hK, hcov, hb, M.eventually_isCompact_fibre,
      tendsto_logLength.eventually (eventually_gt_atTop 0), self_mem_nhdsWithin]
      with τ hFτ hcτ hψτ hKτ hcovτ hbτ hk hL hτ
    intro u hu
    have him := subset_antisymm hFτ.2.1.image_subset hFτ.2.2
    obtain ⟨r, hr, hv⟩ := hu.pullback hN hτ hL hk hFτ.1 him hcτ hψτ hKτ
    let W := (A.fibre (τ ^ N)).indicator (fun y => Skoda.exponentialWeight (N * α) (u y))
    have hmeas := (A.isClosed_fibre (τ ^ N)).measurableSet
    have hw : Measurable W := Skoda.measurable_indicator_exponentialWeight hmeas hu.1 _
    have hh : Measurable (fun y => D⁻¹ * W y) := measurable_const.mul hw
    have hbound := hbτ _ hv _ hh (fun x hx => by
      have hrel : |ψ τ x / logLength τ| ≤ K := by
        rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]
        exact hKτ x hx
      have hwx : W (F x) = Skoda.exponentialWeight (N * α) (u (F x)) :=
        indicator_of_mem (hFτ.2.1 hx) _
      rw [hwx]
      exact (mul_le_mul_right (exponentialWeight_le_scaled
        (Nat.cast_pos.mpr hN) hα hrel hr _) D⁻¹).trans_eq
          (ENNReal.inv_mul_cancel_left hD hfD))
    rw [inter_eq_self_of_subset_left hcovτ, him] at hbound
    have hnorm := normalizedMeasure_le_of_relative hbound
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hD)] at hnorm
    rw [← Skoda.lintegral_indicator_exponentialWeight_eq hmeas Subset.rfl,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact (ENNReal.mul_inv_cancel_left hD hfD).symm.le.trans (mul_le_mul_right hnorm D)
  obtain ⟨δ, hδ, hroot⟩ := small_pow_roots hN hlocal
  refine ⟨δ, N * α, Real.exp (2 * α * K) * C, hδ, by positivity, by positivity, ?_⟩
  intro t ht ht'
  obtain ⟨τ, rfl, hτ⟩ := hroot t ht ht'
  exact hτ

/-- The exact pullback case of the finite chart argument. The local
relative volume estimates are needed only on chart images. -/
theorem uniformSkoda_normalized_of_core (A : FSFamily Y) (M : Model X)
    (F : X → Y) (vol : ℂ → Measure Y) {N : ℕ} (hN : 0 < N)
    (hF : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ContinuousOn F (M.fibre τ) ∧
      MapsTo F (M.fibre τ) (A.fibre (τ ^ N)) ∧ SurjOn F (M.fibre τ) (A.fibre (τ ^ N)))
    (hcmp : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), A.Compares M τ F (fun _ => 0))
    (hcore : ∀ c ∈ M.atlas, ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ v, M.Normalized τ v →
        ∀ h : Y → ℝ≥0∞, Measurable h →
          (∀ x ∈ M.fibre τ, h (F x) ≤ Skoda.exponentialWeight α (v x)) →
          (∫⁻ y in F '' (M.fibre τ ∩ c.core), h y ∂vol (τ ^ N)) ≤
            ENNReal.ofReal C * vol (τ ^ N) univ) :
    A.HasSkodaEstimate (fun t => normalizedMeasure (vol t)) :=
  A.uniformSkoda_normalized_of_core_with_comparison M F vol hN hF (ψ := fun _ _ => 0)
    (K := 0) hcmp (.of_forall fun _ => continuousOn_const) (.of_forall fun _ _ _ => by simp) hcore

end FSFamily
end UniformSkoda
