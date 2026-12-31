module

public import UniformSkoda.Reduction.Modification

/-!
# Analytic reduction for the uniform Skoda estimate

Li, §3.2. Starting with equations on a smooth ambient complex manifold,
we obtain a proper space over the new disc, with connected nearby fibres,
centred open product parametrizations and a fibrewise bijection to the
original family after a single finite base change. In these charts the
map is an explicit coordinatewise power followed by the modification.

The construction stops at this analytic conclusion. A smooth projective
semistable scheme would require further work at quotient singularities.
-/

public section
noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace UniformSkoda.Reduction

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {d n c : ℕ}

namespace Modification

scoped instance instCompletelyRegular (X : AnalyticManifold.{u} ℂ (Fin d → ℂ)) :
    CompletelyRegularSpace X := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin d → ℂ) X
  infer_instance

/-- A modification equipped with a power atlas on its base change. The
old charts are analytic. The new atlas is the explicit family of power
parametrizations on the separated space. -/
structure Uniformization (B : Modification M S t d) where
  /-- Common degree and old charts. -/
  R : Ramification B.π
  /-- The product geometry of the new space. -/
  model : Model R.Space
  base_eq : model.π = R.base
  atlas_eq : model.atlas = R.charts
  analytic : ∀ a ∈ R.atlas, AnalyticChart (Fin d → ℂ) d a

variable (B : Modification M S t d)

/-- The analytic reduction can be made subordinate to arbitrarily small
neighbourhoods on the modification. It allows one fixed potential per
neighbourhood, even a degenerate one. -/
theorem uniformize (ht : Continuous t)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : S => t y) ⁻¹' closedBall 0 ρ))
    (hconn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsPreconnected ((fun y : S => t y) ⁻¹' {s}))
    (V : B.X → Set B.X) (φ : B.X → B.X → ℝ)
    (hv : ∀ x, B.π x = 0 → V x ∈ 𝓝 x ∧ ContinuousOn (φ x) (V x)) :
    ∃ L : B.Uniformization, ∀ a ∈ L.R.atlas,
      MapsTo a.c.map (closedBall 0 1) (V (a.c.map 0)) ∧ a.c.pot = φ (a.c.map 0) ∘ a.c.map := by
  let s : Set (MonomialChart B.π) := {a | AnalyticChart (Fin d → ℂ) d a ∧
    MapsTo a.c.map (closedBall 0 1) (V (a.c.map 0)) ∧ a.c.pot = φ (a.c.map 0) ∘ a.c.map}
  have hc : ∀ x, B.π x = 0 → ∃ a ∈ s, a.c.map 0 = x := by
    intro x hx
    obtain ⟨a, ha, ha', hs, hf⟩ := (B.monomial x hx).shrink (hv x hx).1 (hv x hx).2
    refine ⟨a, ⟨ha', ?_, ?_⟩, ha⟩
    · rwa [ha]
    · rwa [ha]
  have han : ∀ a ∈ s, AnalyticChart (Fin d → ℂ) d a := fun _ ha => ha.1
  obtain ⟨R, hR, N, hπ, ha, _, _⟩ := exists_reduced_atlas (B.continuous_π ht)
    (B.proper_at_zero hp) (B.connected ht hconn) s hc (compatible_of_analytic han)
  exact ⟨⟨R, N, hπ, ha, fun a h => han a (hR ▸ h)⟩, fun a h =>
    (show a ∈ s by rwa [← hR]).2⟩

namespace Uniformization

variable {B} (L : B.Uniformization)

/-- Map to the original family. -/
@[expose] def map : L.R.Space → S := B.f ∘ L.R.down

@[fun_prop] theorem continuous_map : Continuous L.map := B.continuous_f.comp L.R.continuous_down

theorem equation (ht : Continuous t) (x : L.R.Space) :
    t (L.map x) = L.model.π x ^ L.R.N := by
  rw [L.base_eq]
  exact L.R.equation (B.continuous_π ht) x

theorem fibre_bij (ht : Continuous t) {τ : ℂ} (hτ : τ ≠ 0) :
    BijOn L.map (L.model.fibre τ) ((fun y : S => t y) ⁻¹' {τ ^ L.R.N}) := by
  rw [Model.fibre, L.base_eq]
  exact (B.fibre_bij (pow_ne_zero _ hτ)).comp
    ⟨L.R.mapsTo_down (B.continuous_π ht) τ, L.R.injOn_down (B.continuous_π ht) hτ,
      L.R.surjOn_down hτ⟩

theorem map_chart (k : Kummer B.π L.R.N) (hk : k.d ∈ L.R.atlas)
    {z : Ambient k.d.c.p k.d.c.q} (hz : z ∈ ball 0 1) :
    L.map ((L.R.chart k hk).map z) = B.f (k.d.c.map (powerCoordinates k.e z)) :=
  congrArg B.f (L.R.down_chart k hk hz)

end Uniformization
end Modification

/-- Analytic reduction from an embedded family. Only regularity and fixed
codimension away from zero, properness over a closed disc, and connectedness
of the nearby fibres enter. In particular there is no model, base change,
vanishing order or normal crossings condition in the hypotheses. -/
theorem exists_analytic_reduction (ψ : E ≃L[ℂ] (Fin n → ℂ))
    (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) (J : AnalyticManifold.IdealSheaf M)
    (hreg : J.support \ {x | t x = 0} ⊆ J.regularLocus)
    (had : HasAdaptedCharts ψ (J.support \ {x | t x = 0}) c)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : J.support => t y) ⁻¹' closedBall 0 ρ))
    (hconn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsPreconnected ((fun y : J.support => t y) ⁻¹' {s})) :
    ∃ B : Modification M J.support t (n - c), ∃ L : B.Uniformization,
      Continuous L.map ∧ (∀ x, t (L.map x) = L.model.π x ^ L.R.N) ∧
        ∀ τ : ℂ, τ ≠ 0 →
          BijOn L.map (L.model.fibre τ) ((fun y : J.support => t y) ⁻¹' {τ ^ L.R.N}) := by
  obtain ⟨B⟩ := exists_modification ψ ht J hreg had
  obtain ⟨L, _⟩ := B.uniformize ht.continuous hp hconn (fun _ => univ) (fun _ _ => 0)
    (fun _ _ => ⟨univ_mem, continuousOn_const⟩)
  exact ⟨B, L, L.continuous_map, L.equation ht.continuous, fun _ => L.fibre_bij ht.continuous⟩

end UniformSkoda.Reduction
