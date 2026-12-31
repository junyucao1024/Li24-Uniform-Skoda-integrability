module

public import UniformSkoda.WeightedGrowthGlobal

/-!
# Common integral shift after finite base change

Li, §§3.1–3.2. The total form is first pulled back above t = τ^N.
Its fibre mass acquires the squared norm of the base derivative.
Multiplication of the total form by τ^(−k) multiplies this mass by
|τ|^(−2k). Both factors cancel in probability normalization. The chart
estimates below apply to an arbitrary common integer k, including for
a chart with no minimizing components.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y] {p N : ℕ}

/-- Weights of a chart relative to a common order k. -/
@[expose] def shiftedOrders (n : Option (Fin p) → ℤ) (k : ℤ) (i : Option (Fin p)) : ℝ :=
  ((n i - k : ℤ) : ℝ)

/-- Under a common base change, the comparison of powers is equivalent
to the comparison of the integer orders upstairs. -/
theorem massPower_le_iff {p' : ℕ} (hN : 0 < N)
    (n : Option (Fin p) → ℤ) (n' : Option (Fin p') → ℤ) :
    massPower N n ≤ massPower N n' ↔ minOrder n ≤ minOrder n' := by
  rw [massPower, massPower, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hN),
    mul_le_mul_iff_right₀ zero_lt_two, sub_le_sub_iff_right, add_le_add_iff_right]
  exact_mod_cast Iff.rfl

/-- The global minimizer gives nonnegative weights in every chart and
controls the number of zero weights even outside the chosen finite cover. -/
theorem shiftedOrders_bounds {p' : ℕ} (n : Option (Fin p) → ℤ) (n' : Option (Fin p') → ℤ)
    (h : minOrder n ≤ minOrder n') (hm : minOrder n = minOrder n' → logOrder n' ≤ logOrder n) :
    (∀ i, 0 ≤ shiftedOrders n' (minOrder n) i) ∧
      (Finset.univ.filter (fun i => shiftedOrders n' (minOrder n) i = 0)).card ≤ logOrder n + 1 := by
  have hmin (i) : minOrder n' ≤ n' i := Finset.inf'_le _ (Finset.mem_univ i)
  constructor
  · intro i
    unfold shiftedOrders
    exact_mod_cast sub_nonneg.mpr (h.trans (hmin i))
  · rcases h.eq_or_lt with he | he
    · rw [he]
      change (Finset.univ.filter (fun i => normalizedOrders n' i = 0)).card ≤ _
      rw [card_minimizers]
      exact Nat.succ_le_succ (hm he)
    · have hn (i) : shiftedOrders n' (minOrder n) i ≠ 0 := by
        apply ne_of_gt
        unfold shiftedOrders
        exact_mod_cast sub_pos.mpr (he.trans_le (hmin i))
      simp [hn]

/-- Base-changed and shifted fibre mass, viewed on the original fibre.
The analytic image map may have more than one sheet in a single chart. -/
@[expose] def ramifiedVolume (vol : ℂ → Measure Y) (N : ℕ) (k : ℤ) (τ : ℂ) : Measure Y :=
  ENNReal.ofReal (‖τ ^ (-k)‖ ^ 2 * ‖(N : ℂ) * τ ^ (N - 1)‖ ^ 2) • vol (τ ^ N)

theorem ramifiedVolume_normalized (vol : ℂ → Measure Y) (hN : 0 < N) (k : ℤ)
    {τ : ℂ} (hτ : τ ≠ 0) :
    normalizedMeasure (ramifiedVolume vol N k τ) = normalizedMeasure (vol (τ ^ N)) := by
  have hR : 0 < ‖τ ^ (-k)‖ ^ 2 * ‖(N : ℂ) * τ ^ (N - 1)‖ ^ 2 :=
    mul_pos (pow_pos (norm_pos_iff.mpr (zpow_ne_zero _ hτ)) _)
      (pow_pos (norm_pos_iff.mpr
        (mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero _ hτ))) _)
  exact normalizedMeasure_smul _ (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top

/-- The common integer shift removes the entire power of the original
parameter when the global exponents are attained on a chart of orders n. -/
theorem MassGrowth.ramified {vol : ℂ → Measure Y} (hN : 0 < N) (n : Option (Fin p) → ℤ)
    {m : ℕ} (h : MassGrowth (fun t => vol t univ) (massPower N n) m) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      ENNReal.ofReal (b * logLength τ ^ m) ≤ ramifiedVolume vol N (minOrder n) τ univ ∧
      ramifiedVolume vol N (minOrder n) τ univ ≤ ENNReal.ofReal (B * logLength τ ^ m) := by
  obtain ⟨b, B, hb, hB, hm⟩ := h
  let K := (N : ℝ) ^ 2 * (N : ℝ) ^ m
  have hK : 0 < K := by unfold K; positivity
  refine ⟨b * K, B * K, mul_pos hb hK, mul_pos hB hK, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (tendsto_pow_punctured hN).eventually hm]
    with τ hτ hmass
  let R := ‖τ ^ (-minOrder n)‖ ^ 2 * ‖(N : ℂ) * τ ^ (N - 1)‖ ^ 2
  have hR : 0 ≤ R := by unfold R; positivity
  have he (c : ℝ) : ENNReal.ofReal R *
      ENNReal.ofReal (c * massScale (massPower N n) m (τ ^ N)) =
      ENNReal.ofReal (c * K * logLength τ ^ m) := by
    rw [← ENNReal.ofReal_mul hR, mul_left_comm R,
      show R * massScale (massPower N n) m (τ ^ N) = K * logLength τ ^ m from
        massScale_base_change hN hτ n m, mul_assoc c K]
  rw [← he b, ← he B, ramifiedVolume, smul_apply, smul_eq_mul]
  exact ⟨mul_le_mul_right hmass.1 _, mul_le_mul_right hmass.2 _⟩

/-- Chart comparison for the common shift, with no assumption that
the local minimum equals that common shift. -/
theorem Chart.fibreIntegral_shift_bounds (c : Chart X) {g φ : Ambient c.p c.q → ℂ}
    {n : Option (Fin c.p) → ℤ} (hg : HasOrders g φ n) (hφ : ContinuousOn φ (ball 0 1))
    (hn : ∀ w ∈ ball 0 1, φ w ≠ 0) (k : ℤ) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ t : ℂ, t ≠ 0 → ∀ f : X → ℝ≥0∞,
      let J := ∫⁻ z in innerBox c.p c.q (c.length t),
        logWeight (c.length t) (shiftedOrders n k) z * f (c.lift t z)
      let R := ENNReal.ofReal (‖t ^ (-k)‖ ^ 2)
      ENNReal.ofReal b * J ≤ R * c.fibreIntegral g t f ∧
        R * c.fibreIntegral g t f ≤ ENNReal.ofReal B * J := by
  let ψ (w : Ambient c.p c.q) := c.a ^ (-k) * φ w / c.a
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
  rw [c.fibreIntegral_shift hg k ht f]
  exact ⟨unit_innerBox_lower (shiftedOrders n k) (φ := fun z => ψ (logParam (t / c.a) z))
      (fun _ hz => (h _ (c.logParam_mem_coreDomain ht hz)).1) _,
    unit_innerBox_upper (shiftedOrders n k) (φ := fun z => ψ (logParam (t / c.a) z))
      (fun _ hz => (h _ (c.logParam_mem_coreDomain ht hz)).2) _⟩

namespace Model

variable [TopologicalSpace Y] [T2Space Y] [BorelSpace Y]
    {M : Model X} {c : Chart X} {F : X → Y} {f : Ambient c.p c.q → Y}
    {a : ℂ} {e m : Option (Fin c.p) → ℕ}
    {g : Ambient c.p c.q → ℂ} {vol : ℂ → Measure Y}

/-- The shifted mass on the image chart lies between two multiples of
the same weighted integral. The lower multiple includes the reciprocal
of the explicit upper bound for the independent covering multiplicity. -/
theorem graph_core_shift_bounds (hc : c ∈ M.atlas) (hN : 0 < N)
    (hem : ∀ i, e i * m i = N) (ha : c.a ^ N = a)
    (hf : ContinuousOn f (Branches.punctured c.p c.q))
    (hi : InjOn f (Branches.punctured c.p c.q))
    (hF : ∀ w ∈ Branches.punctured c.p c.q, F (c.map w) = f (powerCoordinates e w))
    {φ : Ambient c.p c.q → ℂ} {n : Option (Fin c.p) → ℤ}
    (hg : HasOrders (pullbackCoefficient e g) φ n)
    (hφ : ContinuousOn φ (ball 0 1)) (hn : ∀ w ∈ ball 0 1, φ w ≠ 0)
    (hv : GraphVolume vol f a m g) (k : ℤ) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
      ∀ h : Y → ℝ≥0∞, Measurable h →
        let I := ∫⁻ y in F '' (M.fibre τ ∩ c.core), h y ∂ramifiedVolume vol N k τ
        let J := ∫⁻ z in innerBox c.p c.q (c.length τ),
          logWeight (c.length τ) (shiftedOrders n k) z * h (F (c.lift τ z))
        ENNReal.ofReal (b / (∏ j, e (some j) : ℕ)) * J ≤ I ∧ I ≤ ENNReal.ofReal B * J := by
  obtain ⟨b, B, hb, hB, h⟩ := c.fibreIntegral_shift_bounds hg hφ hn k
  let d := ∏ j, e (some j)
  have hd : 0 < d := Finset.prod_pos fun i _ =>
    Nat.pos_of_mul_pos_right ((hem (some i)).symm ▸ hN)
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨b, B, hb, hB, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hv.base_change hN] with τ hτ hvol
  intro H hH
  have h₁ := (M.graph_core_bounds hc hN hem ha hτ hf hi hF hvol).2 H hH
  have h₂ := h τ hτ (H ∘ F)
  dsimp only
  rw [ramifiedVolume, setLIntegral_smul_measure, smul_eq_mul,
    ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  constructor
  · apply (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr hd').ne' ENNReal.ofReal_ne_top).mp
    rw [← mul_assoc, ← ENNReal.ofReal_mul hd'.le, mul_div_cancel₀ _ hd'.ne',
      mul_left_comm (ENNReal.ofReal d), mul_left_comm (ENNReal.ofReal d),
      ENNReal.ofReal_natCast]
    exact h₂.1.trans (mul_le_mul_right h₁.2 _)
  · exact (mul_le_mul_right h₁.1 _).trans h₂.2

end Model

end UniformSkoda
