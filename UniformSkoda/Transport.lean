module

public import UniformSkoda.TransportFamily
import UniformSkoda.Skoda.MeasurableWeight
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Transport along a finite base change

Li, §3.2. Given a model satisfying the uniform estimate, continuous
surjections identifying the punctured fibres and their measures, and the
local potential comparison, the estimate descends along `t = τ^d`.
The exponent is multiplied by `d`. For a relative potential of size at
most `K logLength τ`, normalization costs at most `exp (2 α K)`.
There is no unit mass assumption. The construction of the geometric
comparison and the existence of a suitable model remain separate.
-/

public section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda

/-- A sufficiently small nonzero parameter has a root in every prescribed
punctured neighbourhood. No continuous branch of roots is required. -/
theorem small_pow_roots {d : ℕ} (hd : 0 < d) {P : ℂ → Prop}
    (h : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), P τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → ∃ τ : ℂ, τ ^ d = t ∧ P τ := by
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨ε ^ d, pow_pos hε _, ?_⟩
  intro t ht ht'
  obtain ⟨τ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hd
  have hτ : τ ≠ 0 := by
    intro e
    rw [e, zero_pow hd.ne', norm_zero] at ht
    exact lt_irrefl _ ht
  refine ⟨τ, rfl, he ⟨?_, hτ⟩⟩
  rw [mem_ball, dist_zero_right]
  rw [norm_pow] at ht'
  exact lt_of_not_ge fun hle => (not_le.mpr ht') (pow_le_pow_left₀ hε.le hle _)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem Model.eventually_isCompact_fibre (M : Model X) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℂ), IsCompact (M.fibre τ) := by
  obtain ⟨ρ, hρ, hk⟩ := M.proper
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) hρ)] with τ hτ
  refine hk.of_isClosed_subset (M.isClosed_fibre τ) ?_
  intro x hx
  exact show M.π x ∈ closedBall 0 ρ by rwa [M.mem_fibre.mp hx]

variable [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {M : Model X} {A : FSFamily Y} {μ : ℂ → Measure X} {ν : ℂ → Measure Y}
    {d : ℕ} {τ : ℂ} {F : X → Y} {ψ : X → ℝ}

/-- The geometric map is onto the indicated fibre and pushes forward
the measure there. Nothing about integrability or potentials is included. -/
@[expose] def FSFamily.FibreMap (A : FSFamily Y) (M : Model X) (τ : ℂ) (d : ℕ)
    (F : X → Y) (μ : Measure X) (ν : Measure Y) : Prop :=
  ContinuousOn F (M.fibre τ) ∧ F '' M.fibre τ = A.fibre (τ ^ d) ∧
    (μ.restrict (M.fibre τ)).map F = ν.restrict (A.fibre (τ ^ d))

/-- One fibre of the transfer. The exponential weight is measured only
on that fibre, with no measurability imposed outside it. -/
theorem FSFamily.Normalized.transport_bound {u : Y → EReal}
    (hu : A.Normalized (τ ^ d) u) (hd : 0 < d) (hτ : τ ≠ 0) (hL : 0 < logLength τ)
    (hk : IsCompact (M.fibre τ)) {ρ : Measure X} {σ : Measure Y}
    (hF : A.FibreMap M τ d F ρ σ) (hcmp : A.Compares M τ F ψ)
    (hψ : ContinuousOn ψ (M.fibre τ)) {K : ℝ}
    (hK : ∀ x ∈ M.fibre τ, |ψ x| ≤ K * logLength τ)
    {α C : ℝ} (hα : 0 < α)
    (hbound : ∀ v, M.Normalized τ v →
      (∫⁻ x in M.fibre τ, Skoda.exponentialWeight α (v x) ∂ρ) ≤ ENNReal.ofReal C) :
    (∫⁻ y in A.fibre (τ ^ d), Skoda.exponentialWeight (d * α) (u y) ∂σ) ≤
      ENNReal.ofReal (Real.exp (2 * α * K) * C) := by
  obtain ⟨hcont, him, hmap⟩ := hF
  obtain ⟨r, hr, hv⟩ := hu.pullback hd hτ hL hk hcont him hcmp hψ hK
  let v := fun x => ((d : ℝ) : EReal) * u (F x) + ((ψ x / logLength τ - r : ℝ) : EReal)
  have hmeas := (M.isClosed_fibre τ).measurableSet
  have hf := Skoda.aemeasurable_exponentialWeight_restrict
    (A.isClosed_fibre (τ ^ d)).measurableSet hu.1 (d * α) σ
  rw [← hmap] at hf ⊢
  rw [lintegral_map' hf (hcont.aemeasurable hmeas)]
  calc
    _ ≤ ∫⁻ x in M.fibre τ, ENNReal.ofReal (Real.exp (2 * α * K)) *
        Skoda.exponentialWeight α (v x) ∂ρ := by
      apply setLIntegral_mono' hmeas
      intro x hx
      have hb : |ψ x / logLength τ| ≤ K := by
        rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]
        exact hK x hx
      exact exponentialWeight_le_scaled (Nat.cast_pos.mpr hd) hα hb hr _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_right (hbound v hv) _

namespace Model.HasSkodaEstimate

variable {F : ℂ → X → Y} {ψ : ℂ → X → ℝ}

/-- Finite base change with a relative potential. All comparison data are
conditions on the fibres and the local models of the two backgrounds. -/
theorem transport (h : M.HasSkodaEstimate μ) (hd : 0 < d)
    (hF : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), A.FibreMap M τ d (F τ) (μ τ) (ν (τ ^ d)))
    (hcmp : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), A.Compares M τ (F τ) (ψ τ))
    (hψ : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ContinuousOn (ψ τ) (M.fibre τ))
    {K : ℝ} (hK : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ x ∈ M.fibre τ, |ψ τ x| ≤ K * logLength τ) :
    A.HasSkodaEstimate ν := by
  obtain ⟨ε, α, C, hε, hα, hC, hb⟩ := h
  have hlocal : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ u, A.Normalized (τ ^ d) u →
      (∫⁻ y in A.fibre (τ ^ d), Skoda.exponentialWeight (d * α) (u y) ∂ν (τ ^ d)) ≤
        ENNReal.ofReal (Real.exp (2 * α * K) * C) := by
    filter_upwards [hF, hcmp, hψ, hK, M.eventually_isCompact_fibre,
      tendsto_logLength.eventually (eventually_gt_atTop 0), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hε)]
      with τ hFτ hcτ hψτ hKτ hk hL hτ hτε
    intro u hu
    exact hu.transport_bound hd hτ hL hk hFτ hcτ hψτ hKτ hα
      (hb τ (norm_pos_iff.mpr hτ) (by simpa only [mem_ball, dist_zero_right] using hτε))
  obtain ⟨δ, hδ, hroot⟩ := small_pow_roots hd hlocal
  refine ⟨δ, d * α, Real.exp (2 * α * K) * C, hδ, by positivity, by positivity, ?_⟩
  intro t ht ht'
  obtain ⟨τ, rfl, hτ⟩ := hroot t ht ht'
  exact hτ

/-- In the pulled back metric the comparison is exact. The exponent
changes by the degree and the integral constant stays unchanged. -/
theorem transport_pullback (h : M.HasSkodaEstimate μ) (hd : 0 < d)
    (hF : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), A.FibreMap M τ d (F τ) (μ τ) (ν (τ ^ d)))
    (hcmp : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), A.Compares M τ (F τ) (fun _ => 0)) :
    A.HasSkodaEstimate ν :=
  h.transport hd hF (ψ := fun _ _ => 0) hcmp (Eventually.of_forall fun _ => continuousOn_const)
    (K := 0) (Eventually.of_forall fun _ _ _ => by simp)

end Model.HasSkodaEstimate
end UniformSkoda
