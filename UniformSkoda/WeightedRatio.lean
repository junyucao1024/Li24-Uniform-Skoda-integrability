module

public import UniformSkoda.WeightedCanonical
public import UniformSkoda.Uniform
import UniformSkoda.Coordinates

/-!
# Chartwise Skoda estimates for unnormalized fibre forms

Li, §§3.1–3.2. A chart used after a local finite covering need only be
compared with its own mass. In that chart we subtract the *local* minimum
of the component orders. The number of minimizing components gives the
same power of the logarithm in the numerator and denominator. The common
power of the base parameter cancels as well. This local argument allows
different minima on different charts and does not require a choice of
measure on the total space.
-/

public section

noncomputable section

open Set Filter Metric MeasureTheory
open scoped ENNReal Topology

namespace UniformSkoda

variable {X : Type*} [TopologicalSpace X]

namespace Chart

variable (c : Chart X) {g φ : Ambient c.p c.q → ℂ} {n : Option (Fin c.p) → ℤ}

/-- Compare all nonnegative integrals with the weighted logarithmic
integral, keeping the same factor from the base in both directions. -/
theorem fibreIntegral_bounds (hg : HasOrders g φ n) (hφ : ContinuousOn φ (ball 0 1))
    (hn : ∀ w ∈ ball 0 1, φ w ≠ 0) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ t : ℂ, t ≠ 0 → ∀ f : X → ℝ≥0∞,
      let J := ∫⁻ z in innerBox c.p c.q (c.length t),
        logWeight (c.length t) (normalizedOrders n) z * f (c.lift t z)
      let R := ENNReal.ofReal (‖t ^ (-minOrder n)‖ ^ 2)
      ENNReal.ofReal b * J ≤ R * c.fibreIntegral g t f ∧
        R * c.fibreIntegral g t f ≤ ENNReal.ofReal B * J := by
  let ψ (w : Ambient c.p c.q) := c.a ^ (-minOrder n) * φ w / c.a
  have hc : ContinuousOn ψ c.coreDomain :=
    ((hφ.const_mul _).div_const _).mono c.coreDomain_subset
  have hψ (w) (hw : w ∈ c.coreDomain) : ψ w ≠ 0 :=
    div_ne_zero (mul_ne_zero (zpow_ne_zero _ c.a_ne) (hn _ (c.coreDomain_subset hw))) c.a_ne
  have h0 : c.coreDomain.Nonempty := by
    refine ⟨0, fun j => ?_, ?_⟩
    · simpa using (Real.exp_pos (-(c.p + 4 : ℝ))).le
    · simp
  obtain ⟨b, B, hb, hB, h⟩ := unitNorm_bounds c.isCompact_coreDomain h0 hc hψ
  refine ⟨b, B, hb, hB, ?_⟩
  intro t ht f
  dsimp only
  rw [c.fibreIntegral_shift hg _ ht f]
  exact ⟨unit_innerBox_lower (normalizedOrders n) (φ := fun z => ψ (logParam (t / c.a) z))
      (fun _ hz => (h _ (c.logParam_mem_coreDomain ht hz)).1) _,
    unit_innerBox_upper (normalizedOrders n) (φ := fun z => ψ (logParam (t / c.a) z))
      (fun _ hz => (h _ (c.logParam_mem_coreDomain ht hz)).2) _⟩

private theorem local_zero_count {p : ℕ} (n : Option (Fin p) → ℤ) :
    ∃ m : ℕ, (Finset.univ.filter (fun j => normalizedOrders n j = 0)).card = m + 1 := by
  obtain ⟨j, hj⟩ := normalizedOrders_zero n
  have h := Finset.card_pos.mpr (show
    (Finset.univ.filter (fun j => normalizedOrders n j = 0)).Nonempty from
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  exact ⟨(Finset.univ.filter (fun j => normalizedOrders n j = 0)).card - 1, by omega⟩

/-- A fixed chart has positive finite mass for all sufficiently small
nonzero parameters, even when the total form has poles. -/
theorem fibreIntegral_mass (hg : HasOrders g φ n) (hφ : ContinuousOn φ (ball 0 1))
    (hn : ∀ w ∈ ball 0 1, φ w ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), 0 < c.fibreIntegral g t (fun _ => 1) ∧
      c.fibreIntegral g t (fun _ => 1) < ∞ := by
  obtain ⟨m, hm⟩ := local_zero_count n
  obtain ⟨b, B, hb, _, h⟩ := c.fibreIntegral_bounds hg hφ hn
  obtain ⟨T₀, d, hd, hlo⟩ := weighted_innerBox_lower c.q m _
    (normalizedOrders_nonneg n) hm
  obtain ⟨D, _, hup⟩ := weighted_innerBox_upper c.q m _ (normalizedOrders_nonneg n) hm.le
  filter_upwards [self_mem_nhdsWithin, c.eventually_length 1, c.eventually_length T₀]
    with t ht h1 h0
  have hT : 0 < c.length t := zero_lt_one.trans_le h1.1
  have h' := h t ht (fun _ => 1)
  simp only [mul_one] at h'
  have hpos := ENNReal.mul_pos_iff.mpr (And.intro (ENNReal.ofReal_pos.mpr hb)
    ((ENNReal.ofReal_pos.mpr (mul_pos hd (pow_pos hT _))).trans_le (hlo _ h0.1)))
  have hf := h'.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((hup _ h1.1).trans_lt ENNReal.ofReal_lt_top))
  have hmul := ENNReal.mul_pos_iff.mp (hpos.trans_le h'.1)
  exact ⟨hmul.2, lt_top_iff_ne_top.mpr fun htop =>
    hf.ne (ENNReal.mul_eq_top.mpr (Or.inl ⟨hmul.1.ne', htop⟩))⟩

/-- Cancellation of the common factors for an arbitrary test integrand
with uniformly bounded integrals on the translated logarithmic boxes. -/
theorem fibreIntegral_ratio (hg : HasOrders g φ n) (hφ : ContinuousOn φ (ball 0 1))
    (hn : ∀ w ∈ ball 0 1, φ w ≠ 0) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ f : X → ℝ≥0∞,
      (∀ r, (∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) r i) →
        (∫⁻ z in logBox c.p c.q, f (c.lift t (shift c.q r + z))) ≤ ENNReal.ofReal A) →
      c.fibreIntegral g t f ≤ ENNReal.ofReal C * c.fibreIntegral g t (fun _ => 1) := by
  obtain ⟨m, hm⟩ := local_zero_count n
  obtain ⟨b, B, hb, hB, h⟩ := c.fibreIntegral_bounds hg hφ hn
  obtain ⟨T₀, d, hd, hlo⟩ := weighted_innerBox_lower c.q m _
    (normalizedOrders_nonneg n) hm
  obtain ⟨D, hD, hup⟩ := weighted_innerBox c.q m _ (normalizedOrders_nonneg n) hm.le A hA
  let C := B * D / (b * d)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, c.eventually_length 1, c.eventually_length T₀]
    with t ht h1 h0
  intro f hf
  let R := ENNReal.ofReal (‖t ^ (-minOrder n)‖ ^ 2)
  have hR : R ≠ 0 := (ENNReal.ofReal_pos.mpr
    (pow_pos (norm_pos_iff.mpr (zpow_ne_zero _ (show t ≠ 0 from ht))) 2)).ne'
  have hmass := (h t ht (fun _ => 1)).1
  simp only [mul_one] at hmass
  apply (ENNReal.mul_le_mul_iff_right hR ENNReal.ofReal_ne_top).mp
  calc
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (D * c.length t ^ m) :=
      (h t ht f).2.trans (mul_le_mul_right (hup _ h1.1 (f ∘ c.lift t) hf) _)
    _ = ENNReal.ofReal C * (ENNReal.ofReal b * ENNReal.ofReal (d * c.length t ^ m)) := by
      rw [← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_mul hC.le]
      congr 1
      unfold C
      field_simp
    _ ≤ ENNReal.ofReal C * (R * c.fibreIntegral g t (fun _ => 1)) :=
      mul_le_mul_right ((mul_le_mul_right (hlo _ h0.1) _).trans hmass) _
    _ = _ := mul_left_comm _ _ _

end Chart

namespace Model

variable {M : Model X} {c : Chart X}

/-- The chart integral only sees values on its fibre. -/
theorem fibreIntegral_mono (hc : c ∈ M.atlas) {t : ℂ} (ht : t ≠ 0)
    (g : Ambient c.p c.q → ℂ) {f h : X → ℝ≥0∞} (hle : ∀ x ∈ M.fibre t, f x ≤ h x) :
    c.fibreIntegral g t f ≤ c.fibreIntegral g t h := by
  refine setLIntegral_mono' (measurableSet_independentBox _ _ _) ?_
  intro z hz
  rw [c.independentBox_eq ht] at hz
  apply mul_le_mul_right
  apply hle
  rw [M.mem_fibre, M.equation c hc _ (c.coreDomain_subset hz.2),
    prod_cartesianFibre _ hz.1, mul_div_cancel₀ _ c.a_ne]

/-- Chartwise estimate in §3.2 on a local cover. The constants are chosen
before the parameter, potential and smaller exponent. -/
theorem uniform_fibreIntegral [T2Space X] (hc : c ∈ M.atlas)
    {g φ : Ambient c.p c.q → ℂ} {n : Option (Fin c.p) → ℤ}
    (hg : HasOrders g φ n) (hφ : ContinuousOn φ (ball 0 1))
    (hn : ∀ w ∈ ball 0 1, φ w ≠ 0) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, M.Normalized t u →
      ∀ β ≤ α, c.fibreIntegral g t (fun x => Skoda.exponentialWeight β (u x)) ≤
        ENNReal.ofReal A * c.fibreIntegral g t (fun _ => 1) := by
  obtain ⟨α, A, hα, hA, hbox⟩ := M.uniform_boxes hc
  obtain ⟨C, hC, h⟩ := c.fibreIntegral_ratio hg hφ hn hA
  refine ⟨α, C, hα, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hbox, h] with t ht hbox' h'
  intro u hu β hβ
  apply le_trans _ (h' (fun x => Skoda.exponentialWeight α (u x))
    (fun r hr => (hbox' u hu r hr).2))
  exact M.fibreIntegral_mono hc ht g (fun _ hx => weight_le_of_nonpos hβ (hu.nonpos hx))

end Model

end UniformSkoda
