module

public import UniformSkoda.WeightedGraphCore
public import UniformSkoda.TransportFamily

/-!
# The power and logarithmic order of a single chart mass

Li, §3.1. We retain the power of the parameter removed by normalizing
the original top form. On a reduced chart the logarithmic exponent is
one less than the number of orders attaining the minimum. For a local
cover above the base change t = τ^N, the total top form contributes the
pulled-back orders, and division by the derivative of the base gives
the additional power −2(N−1) in τ. The finite covering multiplicity is
kept in the constants of the two-sided estimate.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

variable {p : ℕ}

/-- The dimension of the face of minimizing orders on the reduced chart. -/
@[expose] def logOrder (n : Option (Fin p) → ℤ) : ℕ :=
  (Finset.univ.filter (fun i => normalizedOrders n i = 0)).card - 1

theorem card_minimizers (n : Option (Fin p) → ℤ) :
    (Finset.univ.filter (fun i => normalizedOrders n i = 0)).card = logOrder n + 1 := by
  obtain ⟨j, hj⟩ := normalizedOrders_zero n
  have h := Finset.card_pos.mpr (show
    (Finset.univ.filter (fun i => normalizedOrders n i = 0)).Nonempty from
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  unfold logOrder
  omega

theorem logOrder_le (n : Option (Fin p) → ℤ) : logOrder n ≤ p := by
  have h := Finset.card_filter_le Finset.univ (fun i => normalizedOrders n i = 0)
  rw [card_minimizers, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at h
  omega

/-- Rational exponent of the original parameter when the orders upstairs
are n and the common base change has degree N. -/
@[expose] def massPower (N : ℕ) (n : Option (Fin p) → ℤ) : ℚ :=
  2 * ((minOrder n : ℚ) + 1 - N) / N

/-- A power of the original radius times a power of its log length. -/
@[expose] def massScale (e : ℚ) (m : ℕ) (t : ℂ) : ℝ :=
  ‖t‖ ^ (e : ℝ) * logLength t ^ m

theorem massScale_pos {t : ℂ} (ht : t ≠ 0) (hL : 0 < logLength t) (e : ℚ) (m : ℕ) :
    0 < massScale e m t :=
  mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr ht) _) (pow_pos hL _)

/-- Scaling under the base change, including the base Jacobian and
the common order removed from the pulled-back top form. -/
theorem massScale_base_change {N : ℕ} (hN : 0 < N) {τ : ℂ} (hτ : τ ≠ 0)
    (n : Option (Fin p) → ℤ) (m : ℕ) :
    ‖τ ^ (-minOrder n)‖ ^ 2 * ‖(N : ℂ) * τ ^ (N - 1)‖ ^ 2 *
        massScale (massPower N n) m (τ ^ N) =
      (N : ℝ) ^ 2 * (N : ℝ) ^ m * logLength τ ^ m := by
  have ht := norm_pos_iff.mpr hτ
  have hpow : ‖τ ^ (-minOrder n)‖ ^ 2 * ‖τ ^ (N - 1)‖ ^ 2 *
      ‖τ ^ N‖ ^ (massPower N n : ℝ) = 1 := by
    rw [norm_zpow, norm_pow, norm_pow, ← Real.rpow_intCast,
      ← Real.rpow_mul_natCast ht.le _ 2,
      ← Real.rpow_natCast ‖τ‖ (N - 1), ← Real.rpow_mul_natCast ht.le _ 2,
      ← Real.rpow_natCast_mul ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht]
    rw [show (_ + _ + _ : ℝ) = 0 from ?_, Real.rpow_zero]
    rw [massPower, Nat.cast_sub hN]
    push_cast
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp
    ring
  rw [massScale, logLength_pow, mul_pow, norm_mul, Complex.norm_natCast, mul_pow]
  calc
    _ = (N : ℝ) ^ 2 * N ^ m * logLength τ ^ m *
        (‖τ ^ (-minOrder n)‖ ^ 2 * ‖τ ^ (N - 1)‖ ^ 2 * ‖τ ^ N‖ ^ (massPower N n : ℝ)) := by
      ring
    _ = _ := by rw [hpow, mul_one]

namespace Chart

variable {X : Type*} [TopologicalSpace X] (c : Chart X)
  {g φ : Ambient c.p c.q → ℂ} {n : Option (Fin c.p) → ℤ}

/-- Two-sided chart mass after removing its least order. No normalization
of a global measure or choice of global component labels is involved. -/
theorem fibreIntegral_growth (hg : HasOrders g φ n) (hφ : ContinuousOn φ (ball 0 1))
    (hn : ∀ w ∈ ball 0 1, φ w ≠ 0) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      let J := ENNReal.ofReal (‖t ^ (-minOrder n)‖ ^ 2) * c.fibreIntegral g t (fun _ => 1)
      ENNReal.ofReal (b * logLength t ^ logOrder n) ≤ J ∧
        J ≤ ENNReal.ofReal (B * logLength t ^ logOrder n) := by
  obtain ⟨b, B, hb, hB, h⟩ := c.fibreIntegral_bounds hg hφ hn
  obtain ⟨T₀, d, hd, hlo⟩ := weighted_innerBox_lower c.q _ _
    (normalizedOrders_nonneg n) (card_minimizers n)
  obtain ⟨D, hD, hup⟩ := weighted_innerBox_upper c.q _ _
    (normalizedOrders_nonneg n) (card_minimizers n).le
  let m := logOrder n
  refine ⟨b * d / 2 ^ m, B * D * 2 ^ m, by positivity, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, c.eventually_length 1, c.eventually_length T₀,
    tendsto_logLength.eventually (eventually_ge_atTop 0)] with t ht h1 h0 hL
  have h' := h t ht (fun _ => 1)
  simp only [mul_one] at h'
  constructor
  · apply le_trans _ ((mul_le_mul_right (hlo _ h0.1) _).trans h'.1)
    rw [← ENNReal.ofReal_mul hb.le]
    apply ENNReal.ofReal_le_ofReal
    have hpow := pow_le_pow_left₀ (div_nonneg hL zero_le_two)
      (show logLength t / 2 ≤ c.length t by linarith [h1.2.1]) m
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hd.le) hb.le)
    rw [div_pow]
    exact le_of_eq (by unfold m; ring)
  · apply (h'.2.trans (mul_le_mul_right (hup _ h1.1) _)).trans
    rw [← ENNReal.ofReal_mul hB.le]
    apply ENNReal.ofReal_le_ofReal
    have hpow := pow_le_pow_left₀ (zero_le_one.trans h1.1) h1.2.2 m
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hD.le) hB.le).trans
    rw [mul_pow]
    exact le_of_eq (by unfold m; ring)

end Chart

/-- Division by the common scaling. The multiplicity only affects the
lower constant, since every point of the image has at least one lift. -/
theorem remove_mass_scaling {R K d b B L S : ℝ} {V : ℝ≥0∞}
    (hR : 0 < R) (hK : 0 < K) (hd : 0 < d)
    (he : R * S = K * L)
    (hlo : ENNReal.ofReal (b * L) ≤ ENNReal.ofReal R * (ENNReal.ofReal d * V))
    (hup : ENNReal.ofReal R * V ≤ ENNReal.ofReal (B * L)) :
    ENNReal.ofReal (b / (K * d) * S) ≤ V ∧ V ≤ ENNReal.ofReal (B / K * S) := by
  have hm := (ENNReal.ofReal_pos.mpr hR).ne'
  have hm' := (ENNReal.ofReal_pos.mpr hd).ne'
  constructor
  · apply (ENNReal.mul_le_mul_iff_right hm' ENNReal.ofReal_ne_top).mp
    apply (ENNReal.mul_le_mul_iff_right hm ENNReal.ofReal_ne_top).mp
    apply le_trans _ hlo
    rw [← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul hR.le]
    apply le_of_eq
    congr 1
    calc
      _ = b * (R * S) / K := by field_simp
      _ = _ := by rw [he]; field_simp
  · apply (ENNReal.mul_le_mul_iff_right hm ENNReal.ofReal_ne_top).mp
    apply hup.trans
    rw [← ENNReal.ofReal_mul hR.le]
    apply le_of_eq
    congr 1
    calc
      _ = B * (R * S) / K := by rw [he]; field_simp
      _ = _ := by field_simp

namespace Model

variable {X Y : Type*} [TopologicalSpace X] {M : Model X} {c : Chart X}
    {F : X → Y} {f : Ambient c.p c.q → Y}
    {N : ℕ} {a : ℂ} {e m : Option (Fin c.p) → ℕ}
    {g : Ambient c.p c.q → ℂ} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {vol : ℂ → Measure Y}

/-- Two-sided order in the original base variable of the image of one
power chart. The input orders are orders of the pulled-back total form. -/
theorem graph_core_growth_of_orders (hc : c ∈ M.atlas) (hN : 0 < N)
    (hem : ∀ i, e i * m i = N) (ha : c.a ^ N = a)
    (hf : ContinuousOn f (Branches.punctured c.p c.q))
    (hi : InjOn f (Branches.punctured c.p c.q))
    (hF : ∀ w ∈ Branches.punctured c.p c.q, F (c.map w) = f (powerCoordinates e w))
    {φ : Ambient c.p c.q → ℂ} {n : Option (Fin c.p) → ℤ}
    (hg : HasOrders (pullbackCoefficient e g) φ n)
    (hφ : ContinuousOn φ (ball 0 1)) (hn : ∀ w ∈ ball 0 1, φ w ≠ 0)
    (hv : GraphVolume vol f a m g) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      let V := vol (τ ^ N) (F '' (M.fibre τ ∩ c.core))
      let S := massScale (massPower N n) (logOrder n) (τ ^ N)
      ENNReal.ofReal (b * S) ≤ V ∧ V ≤ ENNReal.ofReal (B * S) := by
  obtain ⟨b, B, hb, hB, h⟩ := c.fibreIntegral_growth hg hφ hn
  let d := ∏ j, e (some j)
  have hd : 0 < d := Finset.prod_pos fun i _ =>
    Nat.pos_of_mul_pos_right ((hem (some i)).symm ▸ hN)
  let K := (N : ℝ) ^ 2 * (N : ℝ) ^ logOrder n
  have hK : 0 < K := by unfold K; positivity
  refine ⟨b / (K * d), B / K, by positivity, by positivity, ?_⟩
  filter_upwards [h, hv.base_change hN, self_mem_nhdsWithin] with τ hτ hvτ hne
  have hne' : τ ≠ 0 := hne
  have hp := (M.graph_core_bounds hc hN hem ha hne' hf hi hF hvτ).2 (fun _ => 1) measurable_const
  simp only [setLIntegral_one, Function.comp_def] at hp
  have h₁ : 0 < ‖τ ^ (-minOrder n)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (zpow_ne_zero _ hne')) _
  have h₂ : 0 < ‖(N : ℂ) * τ ^ (N - 1)‖ ^ 2 := pow_pos (norm_pos_iff.mpr
    (mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero _ hne'))) _
  apply remove_mass_scaling (mul_pos h₁ h₂) hK (Nat.cast_pos.mpr hd)
    (massScale_base_change hN hne' n (logOrder n))
  · rw [ENNReal.ofReal_mul h₁.le, ENNReal.ofReal_natCast, mul_assoc]
    exact hτ.1.trans (mul_le_mul_right hp.2 _)
  · rw [ENNReal.ofReal_mul h₁.le, mul_assoc]
    exact (mul_le_mul_right hp.1 _).trans hτ.2

/-- No orders are required a priori. Clearing powers of the original
parameter produces the integer orders n before the power cover. -/
theorem graph_core_growth (hc : c ∈ M.atlas) (hN : 0 < N) (hem : ∀ i, e i * m i = N)
    (ha : c.a ^ N = a) (hf : ContinuousOn f (Branches.punctured c.p c.q))
    (hi : InjOn f (Branches.punctured c.p c.q))
    (hF : ∀ w ∈ Branches.punctured c.p c.q, F (c.map w) = f (powerCoordinates e w))
    {k : ℤ} {G : Ambient c.p c.q → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hne : ∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) → g w ≠ 0)
    (hclear : ∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) → G w = (a * ∏ i, w.1 i ^ m i) ^ k * g w)
    (hv : GraphVolume vol f a m g) :
    ∃ (n : Option (Fin c.p) → ℤ) (b B : ℝ), 0 < b ∧ 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      let V := vol (τ ^ N) (F '' (M.fibre τ ∩ c.core))
      let S := massScale (massPower N (pullbackOrders e n)) (logOrder (pullbackOrders e n)) (τ ^ N)
      ENNReal.ofReal (b * S) ≤ V ∧ V ≤ ENNReal.ofReal (B * S) := by
  have ha' : a ≠ 0 := ha ▸ pow_ne_zero _ c.a_ne
  have he (i) : 0 < e i := Nat.pos_of_mul_pos_right ((hem i).symm ▸ hN)
  obtain ⟨n, φ, hφ, hφ0, hg⟩ := exists_hasOrders_of_cleared ha' m k hG hne hclear
  obtain ⟨ψ, hψ, hψ0, hg'⟩ := hg.pullback_unit he hφ hφ0
  exact ⟨n, M.graph_core_growth_of_orders hc hN hem ha hf hi hF hg' hψ hψ0 hv⟩

end Model

end UniformSkoda
