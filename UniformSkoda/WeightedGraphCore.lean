module

public import UniformSkoda.WeightedGraphVolume
public import UniformSkoda.WeightedHolomorphic
public import UniformSkoda.WeightedRatio

/-!
# Integral estimates on the image of one reduced chart

Li, §3.2. In independent variables the image of the reduced core is
exactly the image of a power patch. We compare the unnormalized integrals
in both directions, including the common factor from the base derivative.
The chartwise estimate then descends to the original fibre with at most
the independent covering degree as loss. We also record the corresponding
identity for suprema.
-/

public section

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Model

variable {X Y : Type*} [TopologicalSpace X] {M : Model X} {c : Chart X}
    {F : X → Y} {f : Ambient c.p c.q → Y}
    {N : ℕ} {a τ : ℂ} {e m : Option (Fin c.p) → ℕ}

/-- Exact equality of chart images, including the closed boundary. -/
theorem image_core_power (hc : c ∈ M.atlas) (hτ : τ ≠ 0)
    (hF : ∀ w ∈ Branches.punctured c.p c.q, F (c.map w) = f (powerCoordinates e w)) :
    F '' (M.fibre τ ∩ c.core) =
      (f ∘ powerCoordinates e ∘ cartesianFibre (τ / c.a)) ''
        independentBox c.p c.q (c.length τ) := by
  have h : M.fibre τ ∩ c.core = (c.map ∘ cartesianFibre (τ / c.a)) ''
      independentBox c.p c.q (c.length τ) := by
    rw [M.core_eq_image hc hτ, image_comp, cartesianFibre_image_independentBox, ← image_comp]
    rfl
  rw [h, ← image_comp]
  have hs := div_ne_zero hτ c.a_ne
  exact image_congr fun z hz =>
    hF _ (mapsTo_cartesianFibre hs (independentBox_subset_independentDomain _ _ hs hz))

/-- A supremum over the image uses the same points as the supremum on
the independent power chart, even when the parametrization has several
sheets. -/
theorem sSup_image_core_power (hc : c ∈ M.atlas) (hτ : τ ≠ 0)
    (hF : ∀ w ∈ Branches.punctured c.p c.q, F (c.map w) = f (powerCoordinates e w))
    {A : Type*} [SupSet A] (u : Y → A) :
    sSup ((u ∘ F) '' (M.fibre τ ∩ c.core)) =
      sSup ((u ∘ f ∘ powerCoordinates e ∘ cartesianFibre (τ / c.a)) ''
        independentBox c.p c.q (c.length τ)) := by
  rw [image_comp, M.image_core_power hc hτ hF, ← image_comp]

variable {g : Ambient c.p c.q → ℂ}

/-- Moving the base derivative outside an integral of a nonnegative test
function. The test function may take the value infinity. -/
theorem fibreIntegral_power_eq (hN : 0 < N) (hem : ∀ i, e i * m i = N)
    (ha : c.a ^ N = a) (hτ : τ ≠ 0)
    (hF : ∀ w ∈ Branches.punctured c.p c.q, F (c.map w) = f (powerCoordinates e w))
    (h : Y → ℝ≥0∞) :
    c.fibreIntegral (pullbackCoefficient e g) τ (h ∘ F) =
      ENNReal.ofReal (‖(N : ℂ) * τ ^ (N - 1)‖ ^ 2) *
        ∫⁻ z in independentBox c.p c.q (c.length τ),
          powerFibreDensity a m e g (τ / c.a) z *
            h (f (powerCoordinates e (cartesianFibre (τ / c.a) z))) := by
  have hs := div_ne_zero hτ c.a_ne
  rw [Chart.fibreIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (measurableSet_independentBox _ _ _) ?_
  intro z hz
  have hw := mapsTo_cartesianFibre hs (independentBox_subset_independentDomain _ _ hs hz)
  dsimp only [Function.comp_apply]
  rw [fibreDensity_pullback hN hem ha c.a_ne hτ g hz.2.1, hF _ hw, mul_assoc]
  rfl

variable [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure Y} {vol : ℂ → Measure Y}

/-- The two comparisons retain exactly the same scaling on the original
fibre. They include measurability of its chart image. -/
theorem graph_core_bounds (hc : c ∈ M.atlas) (hN : 0 < N) (hem : ∀ i, e i * m i = N)
    (ha : c.a ^ N = a) (hτ : τ ≠ 0) (hf : ContinuousOn f (Branches.punctured c.p c.q))
    (hi : InjOn f (Branches.punctured c.p c.q))
    (hF : ∀ w ∈ Branches.punctured c.p c.q, F (c.map w) = f (powerCoordinates e w))
    (hv : GraphVolumeAt ν f a m g (τ ^ N)) :
    let S := F '' (M.fibre τ ∩ c.core)
    let R := ENNReal.ofReal (‖(N : ℂ) * τ ^ (N - 1)‖ ^ 2)
    MeasurableSet S ∧ ∀ h : Y → ℝ≥0∞, Measurable h →
      R * (∫⁻ y in S, h y ∂ν) ≤ c.fibreIntegral (pullbackCoefficient e g) τ (h ∘ F) ∧
      c.fibreIntegral (pullbackCoefficient e g) τ (h ∘ F) ≤
        R * ((↑(∏ j, e (some j)) : ℝ≥0∞) * ∫⁻ y in S, h y ∂ν) := by
  have he (i) : 0 < e i := Nat.pos_of_mul_pos_right ((hem i).symm ▸ hN)
  have hs := div_ne_zero hτ c.a_ne
  obtain ⟨hm, h⟩ := hv.lintegral_power he hem ha c.a_ne hτ hf hi
    (measurableSet_independentBox _ _ (c.length τ)) (independentBox_subset_independentDomain _ _ hs)
  dsimp only
  rw [M.image_core_power hc hτ hF]
  refine ⟨hm, fun u hu => ?_⟩
  rw [fibreIntegral_power_eq hN hem ha hτ hF]
  exact ⟨mul_le_mul_right (h u hu).1 _, mul_le_mul_right (h u hu).2 _⟩

private theorem baseDerivative_pos (hN : 0 < N) (hτ : τ ≠ 0) :
    0 < ENNReal.ofReal (‖(N : ℂ) * τ ^ (N - 1)‖ ^ 2) :=
  ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr (mul_ne_zero
    (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero _ hτ))) _)

omit [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem pulled_orders (hN : 0 < N) (hem : ∀ i, e i * m i = N)
    (ha : c.a ^ N = a) {k : ℤ} {G : Ambient c.p c.q → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1))
    (hne : ∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) → g w ≠ 0)
    (hclear : ∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) → G w = (a * ∏ i, w.1 i ^ m i) ^ k * g w) :
    ∃ (n : Option (Fin c.p) → ℤ) (φ : Ambient c.p c.q → ℂ),
      ContinuousOn φ (ball 0 1) ∧ (∀ w ∈ ball 0 1, φ w ≠ 0) ∧
      HasOrders (pullbackCoefficient e g) φ n := by
  have ha' : a ≠ 0 := ha ▸ pow_ne_zero _ c.a_ne
  have he (i) : 0 < e i := Nat.pos_of_mul_pos_right ((hem i).symm ▸ hN)
  obtain ⟨n, φ, hφ, hφ0, hg⟩ := exists_hasOrders_of_cleared ha' m k hG hne hclear
  exact ⟨_, hg.pullback_unit he hφ hφ0⟩

/-- A fixed chart gives positive finite mass on the image patch of every
sufficiently small nonzero fibre. -/
theorem graph_core_mass (hc : c ∈ M.atlas) (hN : 0 < N) (hem : ∀ i, e i * m i = N)
    (ha : c.a ^ N = a) (hf : ContinuousOn f (Branches.punctured c.p c.q))
    (hi : InjOn f (Branches.punctured c.p c.q))
    (hF : ∀ w ∈ Branches.punctured c.p c.q, F (c.map w) = f (powerCoordinates e w))
    {k : ℤ} {G : Ambient c.p c.q → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hne : ∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) → g w ≠ 0)
    (hclear : ∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) → G w = (a * ∏ i, w.1 i ^ m i) ^ k * g w)
    (hv : GraphVolume vol f a m g) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℂ), 0 < vol (τ ^ N) (F '' (M.fibre τ ∩ c.core)) ∧
      vol (τ ^ N) (F '' (M.fibre τ ∩ c.core)) < ∞ := by
  obtain ⟨_, _, hφ, hφ0, hg⟩ := pulled_orders hN hem ha hG hne hclear
  filter_upwards [hv.base_change hN, c.fibreIntegral_mass hg hφ hφ0, self_mem_nhdsWithin]
    with τ hvol hm hτ
  have H := (M.graph_core_bounds hc hN hem ha hτ hf hi hF hvol).2 (fun _ => 1) measurable_const
  simp only [setLIntegral_one, Function.comp_def] at H
  have hp := ENNReal.mul_pos_iff.mp (hm.1.trans_le H.2)
  refine ⟨(ENNReal.mul_pos_iff.mp hp.2).2, lt_top_iff_ne_top.mpr fun h => ?_⟩
  exact (H.1.trans_lt hm.2).ne (ENNReal.mul_eq_top.mpr (Or.inl ⟨hp.1.ne', h⟩))

/-- The hypothesis on one core in the descent theorem, derived from the
original graph formula, the coefficient with poles cleared, and the
coordinate equations of the local power covering. -/
theorem uniform_graph_core [T2Space X] (hc : c ∈ M.atlas) (hN : 0 < N)
    (hem : ∀ i, e i * m i = N) (ha : c.a ^ N = a)
    (hf : ContinuousOn f (Branches.punctured c.p c.q)) (hi : InjOn f (Branches.punctured c.p c.q))
    (hF : ∀ w ∈ Branches.punctured c.p c.q, F (c.map w) = f (powerCoordinates e w))
    {k : ℤ} {G : Ambient c.p c.q → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hne : ∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) → g w ≠ 0)
    (hclear : ∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) → G w = (a * ∏ i, w.1 i ^ m i) ^ k * g w)
    (hv : GraphVolume vol f a m g) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ v, M.Normalized τ v →
      ∀ h : Y → ℝ≥0∞, Measurable h →
        (∀ x ∈ M.fibre τ, h (F x) ≤ Skoda.exponentialWeight α (v x)) →
        (∫⁻ y in F '' (M.fibre τ ∩ c.core), h y ∂vol (τ ^ N)) ≤
          ENNReal.ofReal C * vol (τ ^ N) univ := by
  obtain ⟨_, _, hφ, hφ0, hg⟩ := pulled_orders hN hem ha hG hne hclear
  obtain ⟨α, A, hα, hA, hsk⟩ := M.uniform_fibreIntegral hc hg hφ hφ0
  let d := ∏ j, e (some j)
  have hd : 0 < d := Finset.prod_pos fun i _ =>
    Nat.pos_of_mul_pos_right ((hem (some i)).symm ▸ hN)
  refine ⟨α, A * (d : ℝ), hα, mul_pos hA (Nat.cast_pos.mpr hd), ?_⟩
  filter_upwards [hv.base_change hN, hsk, self_mem_nhdsWithin] with τ hvol hs hτ
  intro v hv' h hm hh
  let R := ENNReal.ofReal (‖(N : ℂ) * τ ^ (N - 1)‖ ^ 2)
  have hR : R ≠ 0 := (baseDerivative_pos hN hτ).ne'
  have H := (M.graph_core_bounds hc hN hem ha hτ hf hi hF hvol).2
  have H1 := (H (fun _ => 1) measurable_const).2
  simp only [setLIntegral_one, Function.comp_def] at H1
  apply (ENNReal.mul_le_mul_iff_right hR ENNReal.ofReal_ne_top).mp
  calc
    _ ≤ c.fibreIntegral (pullbackCoefficient e g) τ (h ∘ F) := (H h hm).1
    _ ≤ c.fibreIntegral (pullbackCoefficient e g) τ (fun x => Skoda.exponentialWeight α (v x)) :=
      M.fibreIntegral_mono hc hτ _ hh
    _ ≤ ENNReal.ofReal A * c.fibreIntegral (pullbackCoefficient e g) τ (fun _ => 1) :=
      hs v hv' α le_rfl
    _ ≤ ENNReal.ofReal A * (R * (d * vol (τ ^ N) univ)) :=
      mul_le_mul_right (H1.trans (mul_le_mul_right
        (mul_le_mul_right (measure_mono (subset_univ _)) _) _)) _
    _ = _ := by
      rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_natCast, mul_left_comm, mul_assoc]

end UniformSkoda.Model
