module

public import UniformSkoda.Descent.Sheet
public import UniformSkoda.Descent.Atlas
public import UniformSkoda.WeightedRamifiedClass

/-!
# Mass growth and equation (4) on the smooth model

The order vector in the two estimates is the same one, computed from
the cleared ambient form. The patch of a fixed fibre projects with
multiplicity one, so no covering degree enters the patch integral.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Descent

open MeasureTheory Metric Reduction
open scoped Topology ENNReal Manifold ContDiff

universe u v

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d N : ℕ} {S : Snc.Family E X I d}
    {G : Type v} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {M : AnalyticManifold.{u} ℂ G} {U : Set M} {t : M → ℂ}
    {F : X → U} {Ω : CanonicalForm M U t d}

namespace Cover

variable (h : Cover S M t N F)
include h

variable [MeasurableSpace U] [BorelSpace U] {vol : ℂ → Measure U}

theorem core_estimates (hv : Ω.IsVolume vol) (c : Chart X) (hc : c ∈ (h.model Ω).atlas) :
    ∃ l : Option (Fin c.p) → ℤ, logOrder l < d ∧
      (∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
        let V := vol (τ ^ N) (F '' ((h.model Ω).fibre τ ∩ c.core))
        let R := massScale (massPower N l) (logOrder l) (τ ^ N)
        ENNReal.ofReal (b * R) ≤ V ∧ V ≤ ENNReal.ofReal (B * R)) ∧
      ∀ k : ℤ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
        ∀ f : U → ℝ≥0∞, Measurable f →
          (∫⁻ y in F '' ((h.model Ω).fibre τ ∩ c.core), f y ∂ramifiedVolume vol N k τ) ≤
            ENNReal.ofReal B * ∫⁻ z in innerBox c.p c.q (c.length τ),
              logWeight (c.length τ) (shiftedOrders l k) z * f (F (c.lift τ z)) := by
  have hc' := hc
  obtain ⟨P,V,_,hm,rfl,x,hx⟩ := hc'
  let c := P.toChart V hm
  obtain ⟨l,φ,hφ,hφ0,hg⟩ := h.orders P hx
  have hN := h.pos
  have hv' := (tendsto_pow_punctured hN).eventually hv
  refine ⟨l,?_,?_,?_⟩
  · have := P.dim
    exact (logOrder_le _).trans_lt (show P.p < d by omega)
  · obtain ⟨b,B,hb,hB,hg'⟩ := c.fibreIntegral_growth hg hφ hφ0
    let K := (N : ℝ) ^ 2 * (N : ℝ) ^ logOrder l
    have hK : 0 < K := by unfold K; positivity
    refine ⟨b / (K * 1), B / K, by positivity, by positivity, ?_⟩
    filter_upwards [hg',hv',self_mem_nhdsWithin] with τ hp hvol ht
    have hτ : τ ≠ 0 := ht
    have he := h.identity P hτ hvol V hm hc (fun _ => 1) measurable_const
    simp only [setLIntegral_one, Function.comp_def] at he
    have h₁ : 0 < ‖τ ^ (-minOrder l)‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (zpow_ne_zero _ hτ)) _
    have h₂ : 0 < ‖(N : ℂ) * τ ^ (N - 1)‖ ^ 2 := pow_pos (norm_pos_iff.mpr
      (mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero _ hτ))) _
    apply remove_mass_scaling (mul_pos h₁ h₂) hK one_pos
      (massScale_base_change hN hτ l (logOrder l))
    · rw [ENNReal.ofReal_one,one_mul,ENNReal.ofReal_mul h₁.le,mul_assoc,← he]
      exact hp.1
    · rw [ENNReal.ofReal_mul h₁.le,mul_assoc,← he]
      exact hp.2
  · intro k
    obtain ⟨_,B,_,hB,hg'⟩ := c.fibreIntegral_shift_bounds hg hφ hφ0 k
    refine ⟨B,hB,?_⟩
    filter_upwards [hv',self_mem_nhdsWithin] with τ hvol ht
    intro f hf
    rw [ramifiedVolume,setLIntegral_smul_measure,smul_eq_mul,ENNReal.ofReal_mul (sq_nonneg _),
      mul_assoc,← h.identity P ht hvol V hm hc f hf]
    exact (hg' τ ht (f ∘ F)).2

/-- The power and logarithmic exponent of the original mass are attained
on the model. Its global shift gives the Cartesian class comparison. -/
theorem image_estimates (hv : Ω.IsVolume vol)
    (hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ((fun y : U => t y) ⁻¹' {s}).Nonempty) :
    ∃ (l : (c : Chart X) → Option (Fin c.p) → ℤ) (c₀ : Chart X),
      c₀ ∈ (h.model Ω).atlas ∧
      let m := logOrder (l c₀)
      let k := minOrder (l c₀)
      let a := fun c => shiftedOrders (l c) k
      m < d ∧ MassGrowth (fun s => vol s univ) (massPower N (l c₀)) m ∧
        (∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
          ENNReal.ofReal (b * logLength τ ^ m) ≤ ramifiedVolume vol N k τ univ ∧
          ramifiedVolume vol N k τ univ ≤ ENNReal.ofReal (B * logLength τ ^ m)) ∧
        (h.model Ω).Orders m a ∧ (Finset.univ.filter (fun i => a c₀ i = 0)).card = m + 1 ∧
        ∀ c ∈ (h.model Ω).atlas, c.ImageClassUpper (h.model Ω) F vol N m (a c) :=
  (h.model Ω).image_estimates F vol (fun s => (fun y : U => t y) ⁻¹' {s}) h.pos hne
    (hv.mono fun _ hvol => hvol.1) h.onto (h.core_estimates hv)

end Cover

end UniformSkoda.Descent
