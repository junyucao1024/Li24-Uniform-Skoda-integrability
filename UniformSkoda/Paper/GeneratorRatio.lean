module

public import UniformSkoda.Forms.Volume
import Mathlib.Analysis.Complex.AbsMax

/-!
# Comparing two generators of the canonical bundle on a compact fibre

In Li §1, (2), different choices of trivializing section give the same
probability measure. In a full-dimensional parametrization, the ratio
of two sections is a quotient of nowhere-zero holomorphic coefficients.
The determinant of the transition cancels in this quotient. Graphs
through each point give holomorphic coordinates along the fibre. At
a maximum of its modulus the ratio is locally constant, hence constant
on a compact connected fibre. No uniform bound on the ratio is needed.
-/

public section
noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace UniformSkoda

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {n d p q p' q' : ℕ} {s : ℂ}

/-- A single expression for the coefficient suffices in a neighbourhood
of each point of a holomorphic parametrization. -/
theorem CanonicalForm.analyticAt_coefficient (Ω : CanonicalForm M S t d)
    (h : p + q + 1 = d) {f : Ambient p q → S} {V : Set (Ambient p q)}
    (hV : IsOpen V) (hf : ∀ w ∈ V, ParametrizesAt M f w ∧ t (f w) ≠ 0)
    (ht : ContDiffOn ℂ ω (fun w => t (f w)) V) {w} (hw : w ∈ V) :
    AnalyticAt ℂ (Ω.coefficient h f) w := by
  have ha := Ω.analyticAt_patch_numerator h (hf w hw).1 (Ω.mem (f w))
  have hb : AnalyticAt ℂ ((Ω.patch (f w)).coefficient t h (Subtype.val ∘ f)) w :=
    ha.div ((ht.contDiffAt (hV.mem_nhds hw)).analyticAt.pow _) (pow_ne_zero _ (hf w hw).2)
  refine hb.congr ?_
  filter_upwards [hV.eventually_mem hw, (hf w hw).1.1.continuousAt.eventually
    ((Ω.isOpen _).eventually_mem (Ω.mem (f w)))] with z hz hx
  exact (Ω.coefficient_eq h f (hf z hz).1 (hf z hz).2 hx).symm

namespace Reduction.Modification

/-- At a punctured point the value of the quotient is independent of
the parametrization, including the splitting into coordinate blocks. -/
theorem coefficient_div_eq (B : Modification M S t d) (ht : Continuous t)
    (Ω Ψ : CanonicalForm M S t d) (h : p + q + 1 = d) (h' : p' + q' + 1 = d)
    {e : Ambient p q → S} {f : Ambient p' q' → S} {z : Ambient p q} {w : Ambient p' q'}
    (he : ParametrizesAt M e z) (hf : ParametrizesAt M f w) (hn : t (f w) ≠ 0)
    (heq : e z = f w) :
    Ω.coefficient h e z / Ψ.coefficient h e z =
      Ω.coefficient h' f w / Ψ.coefficient h' f w := by
  obtain ⟨g, hg, hgw, hgf⟩ := B.parameter_inverse ht h' hf hn
  rw [← heq] at hg hgw hgf
  let ϕ := g ∘ Subtype.val ∘ e
  have hz : ϕ z = w := hgw
  have hϕ : DifferentiableAt ℂ ϕ z :=
    (contMDiffAt_iff_contDiffAt.mp
      (hg.comp (f := Subtype.val ∘ e) _ he.1)).analyticAt.differentiableAt
  have hi : e =ᶠ[𝓝 z] f ∘ ϕ := by
    filter_upwards [he.continuousAt.eventually hgf] with x hx
    exact hx.symm
  have hc (Φ : CanonicalForm M S t d) := Φ.coefficient_transition h h'
    (show ParametrizesAt M f (ϕ z) by rwa [hz]) (by rwa [hz]) hϕ hi
  have hne := Ω.coefficient_ne h e he (by rwa [heq])
  rw [hc Ω] at hne
  rw [hc Ω, hc Ψ, mul_div_mul_right _ _ (right_ne_zero_of_mul hne), hz]

/-- Every neighbourhood in the fibre is tested by a graph through
the given point. The inverse is first taken in the ambient chart, then
projected to its independent coordinates. -/
theorem graph_map_nhds (B : Modification M S t (n + 1)) (ht : Continuous t)
    (D : GraphChart M S t n s) {z} (hz : z ∈ D.U) :
    Filter.map (D.f ∘ D.σ) (𝓝 z) =
      𝓝[(fun y : S => t y) ⁻¹' {s}] (D.f (D.σ z)) := by
  apply le_antisymm
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨D.continuousOn_graph.continuousAt (D.isOpen_U.mem_nhds hz), ?_⟩
    exact (D.isOpen_U.eventually_mem hz).mono D.base
  obtain ⟨g, hg, hgz, hgf⟩ := B.graph_inverse ht D _ (D.maps hz)
  have hc : Tendsto (fun y : S => g y) (𝓝 (D.f (D.σ z))) (𝓝 (D.σ z)) := by
    have hd : ContinuousAt (fun y : S => g y) (D.f (D.σ z)) :=
      hg.continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
    simpa only [hgz] using hd.tendsto
  intro U hU
  have hv : ∀ᶠ y : S in 𝓝 (D.f (D.σ z)),
      D.f (D.σ (independentProjection (g y))) ∈ U :=
    ((D.tendsto_independentProjection hz).comp hc) (show (D.f ∘ D.σ) ⁻¹' U ∈ 𝓝 z from hU)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hc.eventually (D.eventually_eq_graph hz), hgf, hv] with y hy hg' hV' hyK
  have he : D.σ (independentProjection (g y)) = g y := hy.2 (by rw [hg'.2]; exact hyK)
  rwa [he, hg'.2] at hV'

variable (B : Modification M S t (n + 1)) (ht : Continuous t)
  (hcov : ∀ y : S, t y = s → ∃ D : GraphChart M S t n s, y ∈ (D.f ∘ D.σ) '' D.U)

include B ht hcov

/-- Maximum modulus principle for a function tested in fibre graphs. -/
theorem exists_constant_of_graphs
    (hk : IsCompact ((fun y : S => t y) ⁻¹' {s}))
    (hc : IsConnected ((fun y : S => t y) ⁻¹' {s}))
    (r : S → ℂ) (hr : ∀ D : GraphChart M S t n s, DifferentiableOn ℂ (r ∘ D.f ∘ D.σ) D.U) :
    ∃ a : ℂ, ∀ y : S, t y = s → r y = a := by
  let K := (fun y : S => t y) ⁻¹' {s}
  have hcont : ContinuousOn r K := by
    intro y hy
    obtain ⟨D, z, hz, rfl⟩ := hcov y hy
    change Tendsto r (𝓝[K] (D.f (D.σ z))) (𝓝 (r (D.f (D.σ z))))
    unfold K
    rw [← B.graph_map_nhds ht D hz, Tendsto, Filter.map_map]
    exact ((hr D).continuousOn.continuousAt (D.isOpen_U.mem_nhds hz)).tendsto
  obtain ⟨x, hx, hmax⟩ := hk.exists_isMaxOn hc.nonempty hcont.norm
  have he : ∀ y ∈ K, ∀ᶠ z in 𝓝[K] y, (r y = r x ↔ r z = r x) := by
    intro y hy
    by_cases hxy : r y = r x
    · obtain ⟨D, w, hw, rfl⟩ := hcov y hy
      have hd := D.isOpen_U.eventually_mem hw
      have hm : IsLocalMax (norm ∘ (r ∘ D.f ∘ D.σ)) w := by
        filter_upwards [hd] with v hv
        change ‖r (D.f (D.σ v))‖ ≤ ‖r ((D.f ∘ D.σ) w)‖
        rw [hxy]
        exact hmax (D.base v hv)
      have heq := Complex.eventually_eq_of_isLocalMax_norm
        (hd.mono fun v hv => (hr D).differentiableAt (D.isOpen_U.mem_nhds hv)) hm
      change ∀ᶠ z in 𝓝[(fun y : S => t y) ⁻¹' {s}] (D.f (D.σ w)), _
      rw [← B.graph_map_nhds ht D hw, eventually_map]
      filter_upwards [heq] with v hv
      exact iff_of_true hxy (hv.trans hxy)
    · filter_upwards [(hcont y hy).eventually_ne hxy] with z hz
      exact iff_of_false hxy hz
  refine ⟨r x, fun y hy => ?_⟩
  exact (hc.isPreconnected.induction₂ (fun a b => r a = r x ↔ r b = r x) he
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hx hy).mp rfl

/-- Any two nowhere-zero generators differ on this fibre by the same
single nonzero scalar in all ambient parametrizations. -/
theorem exists_coefficient_scalar
    (hk : IsCompact ((fun y : S => t y) ⁻¹' {s}))
    (hc : IsConnected ((fun y : S => t y) ⁻¹' {s}))
    (Ω Ψ : CanonicalForm M S t (n + 1)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ {p q : ℕ} (h : p + q + 1 = n + 1) {f : Ambient p q → S}
      {w : Ambient p q}, ParametrizesAt M f w → t (f w) = s →
        Ω.coefficient h f w = a * Ψ.coefficient h f w := by
  have hex (y : S) (hy : t y = s) : ∃ a : ℂ, a ≠ 0 ∧
      ∀ {p q : ℕ} (h : p + q + 1 = n + 1) {f : Ambient p q → S} {w : Ambient p q},
        ParametrizesAt M f w → f w = y →
          Ω.coefficient h f w / Ψ.coefficient h f w = a := by
    obtain ⟨D, z, hz, rfl⟩ := hcov y hy
    obtain ⟨hD, hn⟩ := D.param _ (D.maps hz)
    refine ⟨Ω.coefficient D.dim_succ D.f (D.σ z) / Ψ.coefficient D.dim_succ D.f (D.σ z),
      div_ne_zero (Ω.coefficient_ne _ _ hD hn) (Ψ.coefficient_ne _ _ hD hn), ?_⟩
    intro p q h f w hf he
    exact B.coefficient_div_eq ht Ω Ψ h D.dim_succ hf hD hn he
  choose! r hr₀ hr using hex
  have hdiff (D : GraphChart M S t n s) : DifferentiableOn ℂ (r ∘ D.f ∘ D.σ) D.U := by
    intro z hz
    have hd (Φ : CanonicalForm M S t (n + 1)) :
        DifferentiableAt ℂ (Φ.coefficient D.dim_succ D.f ∘ D.σ) z :=
      (Φ.analyticAt_coefficient D.dim_succ D.isOpen_V D.param D.analytic
        (D.maps hz)).differentiableAt.comp _ (D.diff.differentiableAt (D.isOpen_U.mem_nhds hz))
    have hD := D.param _ (D.maps hz)
    apply DifferentiableAt.differentiableWithinAt
    have hn : (Ψ.coefficient D.dim_succ D.f ∘ D.σ) z ≠ 0 :=
      Ψ.coefficient_ne D.dim_succ D.f hD.1 hD.2
    refine ((hd Ω).mul ((hd Ψ).inv hn)).congr_of_eventuallyEq ?_
    filter_upwards [D.isOpen_U.eventually_mem hz] with w hw
    simpa only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv] using
      (hr _ (D.base w hw) D.dim_succ (D.param _ (D.maps hw)).1 rfl).symm
  obtain ⟨a, ha⟩ := B.exists_constant_of_graphs ht hcov hk hc r hdiff
  obtain ⟨y, hy⟩ := hc.nonempty
  refine ⟨a, (ha _ hy) ▸ hr₀ y hy, ?_⟩
  intro p q h f w hf hw
  obtain ⟨D, z, hz, he⟩ := hcov _ hw
  have hn : t (f w) ≠ 0 := by rw [← he]; exact (D.param _ (D.maps hz)).2
  exact (div_eq_iff (Ψ.coefficient_ne _ _ hf hn)).mp ((hr _ hw h hf rfl).trans (ha _ hw))

end Reduction.Modification
end UniformSkoda
