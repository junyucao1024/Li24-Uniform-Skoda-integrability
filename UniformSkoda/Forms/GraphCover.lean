module

public import UniformSkoda.Forms.GraphCoverPower
public import UniformSkoda.Forms.Resolved
import UniformSkoda.Transport

/-!
# Covering nearby fibres by graph charts of the original family

Li §§3.1–3.2. A finite cover of the reduced model near its central fibre
covers all nearby fibres. Over a small nonzero parameter choose any small
root and use the fibre bijection. The local inverse of the independent
powers gives a graph chart through the projected point. The resulting
cover is on the original family.
-/

public section
noncomputable section

open Set Filter Metric Topology
open scoped ContDiff Manifold

namespace UniformSkoda.Reduction.Modification.Uniformization

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {n : ℕ}
  {B : Modification M S t (n + 1)} (L : B.Uniformization)

/-- A graph through the projection of each point in a reduced core. -/
theorem graph_chart_of_mem_core (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t)
    {τ : ℂ} (hτ : τ ≠ 0) {c : Chart L.R.Space} (hc : c ∈ L.model.atlas)
    {x : L.R.Space} (hx : x ∈ L.model.fibre τ ∩ c.core) :
    ∃ D : GraphChart M S t n (τ ^ L.R.N), L.map x ∈ (D.f ∘ D.σ) '' D.U := by
  rw [L.model.core_eq_cartesian_image hc hτ] at hx
  rw [L.atlas_eq] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  obtain ⟨z, hz, rfl⟩ := hx
  have hz' : z ∈ independentDomain k.d.c.p k.d.c.q (τ / k.b) :=
    independentBox_subset_independentDomain _ _ (div_ne_zero hτ k.b_ne) hz
  change ∃ D : GraphChart M S t n (τ ^ L.R.N),
    L.map ((L.R.chart k hk).map (cartesianFibre (p := k.d.c.p) (q := k.d.c.q) (τ / k.b) z)) ∈ (D.f ∘ D.σ) '' D.U
  rw [L.map_chart k hk hz'.2]
  exact GraphChart.exists_of_power ht (L.analytic k.d hk).1 (B.f ∘ k.d.c.map)
    (L.injOn k.d hk) (L.parametrizes k.d hk) (fun w hw => k.d.equation w hw.1)
    (k.d.positive none) k.e_pos k.e_mul k.pow_eq k.b_ne hτ hz'

include L

/-- Every point of a sufficiently small nonzero fibre of the original
family lies in one of the graphs tested in the definition of its volume. -/
theorem graph_cover (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ y ∈ ((fun x : S => t x) ⁻¹' {s}),
      ∃ D : GraphChart M S t n s, y ∈ (D.f ∘ D.σ) '' D.U := by
  obtain ⟨C, hC, hcov⟩ := L.model.finite_cover
  obtain ⟨δ, hδ, hroot⟩ := small_pow_roots L.R.pos hcov
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hδ)] with s hs hδs
  obtain ⟨τ, rfl, hτ⟩ := hroot s (norm_pos_iff.mpr hs) (mem_ball_zero_iff.mp hδs)
  have hτ0 : τ ≠ 0 := fun h => hs (by simp [h, zero_pow L.R.pos.ne'])
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (L.fibre_bij ht.continuous hτ0).surjOn hy
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hτ hx)
  exact L.graph_chart_of_mem_core ht hτ0 (hC c hc) ⟨hx, hxc⟩

/-- The covering field of the fixed-dimensional volume atlas. -/
theorem volumeChart_cover (Ω : CanonicalForm M S t (n + 1))
    (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ y ∈ ((fun x : S => t x) ⁻¹' {s}),
      ∃ c ∈ range (fun D : GraphChart M S t n s => D.toVolumeChart Ω), y ∈ c.map '' c.U := by
  filter_upwards [L.graph_cover ht] with s hs y hy
  obtain ⟨D, hD⟩ := hs y hy
  refine ⟨D.toVolumeChart Ω, ⟨D, rfl⟩, ?_⟩
  rwa [← VolumeChart.target, D.toVolumeChart_target]

end UniformSkoda.Reduction.Modification.Uniformization
