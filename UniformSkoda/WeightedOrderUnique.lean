module

public import UniformSkoda.WeightedCoefficient
import UniformSkoda.Strata

/-!
# Independence of the order from the adapted coordinates

Li, §3.1. At a smooth point of a component a local coefficient is the
corresponding power of the base parameter times a continuous unit. We
restrict to a transverse complex line in one chart. A transition map
preserving points and a frame change by a unit give the same order in
every other chart through that point. Negative orders are allowed. For
the nonreduced intermediate model of §3.2 we take the appropriate power
of the coefficient first.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace UniformSkoda

section Limit

variable {α : Type*} {l : Filter α} [l.NeBot] {t f g : α → ℂ} {a b : ℂ} {m n : ℤ}

private theorem order_not_lt (ht : Tendsto t l (𝓝 0)) (hn : ∀ᶠ x in l, t x ≠ 0)
    (hf : Tendsto f l (𝓝 a)) (ha : a ≠ 0) (hg : Tendsto g l (𝓝 b))
    (he : ∀ᶠ x in l, f x * t x ^ m = g x * t x ^ n) : ¬ m < n := by
  intro h
  have hp := sub_pos.mpr h
  have hlim := hg.mul (ht.zpow₀ (n - m) (Or.inr hp.le))
  rw [zero_zpow _ hp.ne', mul_zero] at hlim
  apply ha
  refine tendsto_nhds_unique_of_eventuallyEq hf hlim ?_
  filter_upwards [he, hn] with x hx ht'
  rw [zpow_sub₀ ht', ← mul_div_assoc, hx.symm, mul_div_cancel_right₀ _ (zpow_ne_zero _ ht')]

/-- A power of a parameter tending to zero is determined by the existence
of a nonzero limiting quotient. -/
theorem order_unique (ht : Tendsto t l (𝓝 0)) (hn : ∀ᶠ x in l, t x ≠ 0)
    (hf : Tendsto f l (𝓝 a)) (ha : a ≠ 0) (hg : Tendsto g l (𝓝 b)) (hb : b ≠ 0)
    (he : ∀ᶠ x in l, f x * t x ^ m = g x * t x ^ n) : m = n :=
  le_antisymm (not_lt.mp (order_not_lt ht hn hg hb hf (he.mono fun _ h => h.symm)))
    (not_lt.mp (order_not_lt ht hn hf ha hg he))

end Limit

variable {X : Type*} [TopologicalSpace X] {π : X → ℂ} {c d : Chart X}
  {μ : Option (Fin c.p) → ℕ} {ν : Option (Fin d.p) → ℕ}

/-- The product equation before a base change, allowing nontrivial
multiplicities. -/
@[expose] def Chart.HasMultiplicities (c : Chart X) (π : X → ℂ)
    (μ : Option (Fin c.p) → ℕ) : Prop :=
  ∀ z ∈ ball 0 1, π (c.map z) = c.a * ∏ i, z.1 i ^ μ i

theorem Model.hasMultiplicities (M : Model X) (hc : c ∈ M.atlas) :
    c.HasMultiplicities M.π (fun _ => 1) := by
  intro z hz
  simpa only [pow_one] using M.equation c hc z hz

private theorem chart_eq_pow {A : Type*} [Fintype A] (w : A → ℂ) (n : A → ℤ)
    (m : A → ℕ) (i : A) (h : ∀ j, w j ≠ 0) :
    (∏ j, w j ^ ((n j * (m i : ℤ)) - (m j : ℤ) * n i)) =
      (∏ j, w j ^ n j) ^ m i / (∏ j, w j ^ m j) ^ n i := by
  rw [← Finset.prod_pow, ← Finset.prod_zpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_sub₀ (h j), zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]

/-- The restriction of the coefficient to a neighbourhood of the smooth
part of one component is a unit times a power of the base parameter. -/
theorem HasOrders.pow_at_face {g φ : Ambient c.p c.q → ℂ} {n : Option (Fin c.p) → ℤ}
    (hg : HasOrders g φ n) (hc : c.HasMultiplicities π μ)
    (hμ : ∀ i, 0 < μ i)
    {i : Option (Fin c.p)} {w : Ambient c.p c.q} (hw : w ∈ c.face i)
    (hφ : ContinuousAt φ w) (hφ0 : φ w ≠ 0) :
    ∃ A : Ambient c.p c.q → ℂ, ContinuousAt A w ∧ A w ≠ 0 ∧
      ∀ z ∈ ball 0 1, π (c.map z) ≠ 0 → g z ^ μ i = A z * π (c.map z) ^ n i := by
  refine ⟨fun z => φ z ^ μ i / c.a ^ n i *
      ∏ j, z.1 j ^ ((n j * (μ i : ℤ)) - (μ j : ℤ) * n i), ?_, ?_, ?_⟩
  · apply ((hφ.pow _).div_const _).mul
    apply tendsto_finsetProd
    intro j _
    have hj : ContinuousAt (fun z : Ambient c.p c.q => z.1 j) w := by fun_prop
    apply hj.zpow₀
    by_cases h : j = i
    · exact Or.inr (by simp [h, mul_comm])
    exact Or.inl (hw.2.2 j h)
  · apply mul_ne_zero (div_ne_zero (pow_ne_zero _ hφ0) (zpow_ne_zero _ c.a_ne))
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    by_cases h : j = i
    · simp [h, mul_comm]
    exact zpow_ne_zero _ (hw.2.2 j h)
  · intro z hz ht
    rw [hc z hz] at ht ⊢
    have hn (j) : z.1 j ≠ 0 := by
      have hj := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) j (Finset.mem_univ _)
      intro h
      exact hj (by rw [h, zero_pow (hμ j).ne'])
    dsimp only
    rw [hg z hz hn, mul_pow, chart_eq_pow z.1 n μ i hn, ← mul_div_mul_comm,
      ← mul_zpow, div_mul_cancel₀ _ (zpow_ne_zero _ ht)]

/-- A transverse line approaches a point of the smooth stratum with the
base parameter tending to zero through nonzero values. -/
theorem Chart.HasMultiplicities.transverse_line (hc : c.HasMultiplicities π μ)
    (hπ : Continuous π) {i : Option (Fin c.p)} (hi : 0 < μ i)
    {w : Ambient c.p c.q} (hw : w ∈ c.face i) :
    ∃ γ : ℂ → Ambient c.p c.q, Tendsto γ (𝓝[≠] 0) (𝓝 w) ∧
      Tendsto (fun s => π (c.map (γ s))) (𝓝[≠] 0) (𝓝 0) ∧
      ∀ᶠ s in 𝓝[≠] 0, π (c.map (γ s)) ≠ 0 := by
  let γ (s : ℂ) : Ambient c.p c.q := (Function.update w.1 i s, w.2)
  have hγ : Continuous γ := by
    unfold γ
    refine Continuous.prodMk (continuous_pi fun j => ?_) continuous_const
    by_cases hj : j = i <;> simp [hj] <;> fun_prop
  have h0 : γ 0 = w := Prod.ext (Function.update_eq_self_iff.mpr hw.2.1.symm) rfl
  have hlim : Tendsto γ (𝓝[≠] 0) (𝓝 w) := by
    simpa only [h0] using (hγ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine ⟨γ, hlim, ?_, ?_⟩
  · have he : π (c.map w) = 0 := by
      rw [hc _ hw.1, Finset.prod_eq_zero (Finset.mem_univ i)
        (show w.1 i ^ μ i = 0 from by rw [hw.2.1, zero_pow hi.ne']), mul_zero]
    simpa only [Function.comp_def, he] using (hπ.tendsto (c.map w)).comp
      ((c.continuousAt_map hw.1).tendsto.comp hlim)
  · filter_upwards [hlim.eventually (isOpen_ball.eventually_mem hw.1),
      self_mem_nhdsWithin] with s hs hne
    rw [hc _ hs]
    refine mul_ne_zero c.a_ne (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ ?_)
    by_cases h : j = i
    · simpa [γ, h] using (show s ≠ 0 from hne)
    · simpa [γ, h] using hw.2.2 j h

/-- The local transition law for the coefficients of a section of a line
bundle, at a point of the central fibre. The frame change `J` for a top
form is the determinant of the coordinate transition. -/
@[expose] def CompatibleAt (π : X → ℂ) (c d : Chart X)
    (g : Ambient c.p c.q → ℂ) (l : Ambient d.p d.q → ℂ)
    (w : Ambient c.p c.q) (v : Ambient d.p d.q) : Prop :=
  ∃ (τ : Ambient c.p c.q → Ambient d.p d.q) (J : Ambient c.p c.q → ℂ),
    ContinuousAt τ w ∧ τ w = v ∧ ContinuousAt J w ∧ J w ≠ 0 ∧
    ∀ᶠ z in 𝓝 w, c.map z = d.map (τ z) ∧
      (π (c.map z) ≠ 0 → g z = J z * l (τ z))

/-- Local orders of compatible coefficients agree along a common smooth
branch. The proofs of existence of the two monomial factorizations may
be independent. -/
theorem CompatibleAt.order_eq_of_multiplicities {g φ : Ambient c.p c.q → ℂ} {l ψ : Ambient d.p d.q → ℂ}
    {n : Option (Fin c.p) → ℤ} {m : Option (Fin d.p) → ℤ}
    {i : Option (Fin c.p)} {j : Option (Fin d.p)}
    {w : Ambient c.p c.q} {v : Ambient d.p d.q}
    (he : CompatibleAt π c d g l w v) (hπ : Continuous π)
    (hc : c.HasMultiplicities π μ) (hd : d.HasMultiplicities π ν)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) (hm : μ i = ν j)
    (hw : w ∈ c.face i) (hv : v ∈ d.face j)
    (hg : HasOrders g φ n) (hφ : ContinuousAt φ w) (hφ0 : φ w ≠ 0)
    (hl : HasOrders l ψ m) (hψ : ContinuousAt ψ v) (hψ0 : ψ v ≠ 0) : n i = m j := by
  obtain ⟨A, hA, hA0, hAg⟩ := hg.pow_at_face hc hμ hw hφ hφ0
  obtain ⟨B, hB, hB0, hBl⟩ := hl.pow_at_face hd hν hv hψ hψ0
  obtain ⟨γ, hγ, ht, hn⟩ := hc.transverse_line hπ (hμ i) hw
  obtain ⟨τ, J, hτ, hτv, hJ, hJ0, h⟩ := he
  have hτγ : Tendsto (τ ∘ γ) (𝓝[≠] 0) (𝓝 v) := hτv ▸ hτ.tendsto.comp hγ
  apply order_unique ht hn (hA.tendsto.comp hγ) hA0
    (((hJ.tendsto.comp hγ).pow (μ i)).mul (hB.tendsto.comp hτγ))
    (mul_ne_zero (pow_ne_zero _ hJ0) hB0)
  filter_upwards [hγ.eventually (isOpen_ball.eventually_mem hw.1),
    hτγ.eventually (isOpen_ball.eventually_mem hv.1), hγ.eventually h, hn]
    with s hs hs' he' hn'
  have hn'' : π (d.map (τ (γ s))) ≠ 0 := he'.1 ▸ hn'
  dsimp only [Function.comp_apply] at hs' ⊢
  rw [← hAg _ hs hn', he'.2 hn', mul_pow, hm, hBl _ hs' hn'', he'.1, mul_assoc]

/-- In a reduced model the same order comparison follows with all
multiplicities equal to one. -/
theorem CompatibleAt.order_eq {M : Model X}
    {g φ : Ambient c.p c.q → ℂ} {l ψ : Ambient d.p d.q → ℂ}
    {n : Option (Fin c.p) → ℤ} {m : Option (Fin d.p) → ℤ}
    {i : Option (Fin c.p)} {j : Option (Fin d.p)}
    {w : Ambient c.p c.q} {v : Ambient d.p d.q}
    (he : CompatibleAt M.π c d g l w v) (hc : c ∈ M.atlas) (hd : d ∈ M.atlas)
    (hw : w ∈ c.face i) (hv : v ∈ d.face j)
    (hg : HasOrders g φ n) (hφ : ContinuousAt φ w) (hφ0 : φ w ≠ 0)
    (hl : HasOrders l ψ m) (hψ : ContinuousAt ψ v) (hψ0 : ψ v ≠ 0) : n i = m j :=
  he.order_eq_of_multiplicities M.continuous (M.hasMultiplicities hc)
    (M.hasMultiplicities hd) (fun _ => zero_lt_one) (fun _ => zero_lt_one)
    rfl hw hv hg hφ hφ0 hl hψ hψ0

end UniformSkoda
