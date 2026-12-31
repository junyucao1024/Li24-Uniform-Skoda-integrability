module

public import UniformSkoda.Descent.Sheet
public import UniformSkoda.Forms.Volume

/-!
# The original fibre volume from the smooth model

The graph over a single local branch covers every point of the fibre
image in the chart. A finite cover and extraction of a small root give
an atlas of the original smooth fibre. A proper modification supplies
the ambient inverse germs for arbitrary changes between graph charts.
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
    [MetricSpace X] [ChartedSpace E X] {n N : ℕ} {S : Snc.Family E X I (n + 1)}
    {G : Type v} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {M : AnalyticManifold.{u} ℂ G} {U : Set M} {t : M → ℂ}
    {F : X → U} {Ω : CanonicalForm M U t (n + 1)}

namespace Cover

variable (h : Cover S M t N F)
include h

theorem graph (ht : ContMDiff 𝓘(ℂ,G) 𝓘(ℂ) ω t) {τ : ℂ} (hτ : τ ≠ 0)
    (P : S.Polydisc) {z : LogSpace P.p P.q}
    (hz : z ∈ independentDomain P.p P.q (τ / P.a)) :
    ∃ D : GraphChart M U t n (τ ^ N),
      F (P.map (cartesianFibre (τ/P.a) z)) ∈ (D.f ∘ D.σ) '' D.U := by
  let W := independentDomain P.p P.q (τ/P.a)
  let σ := cartesianFibre (p := P.p) (q := P.q) (τ/P.a)
  obtain ⟨V,hV,hs,hi,hm⟩ := h.sheet P hτ
  have hp (w) (hw : w ∈ V) := h.parameter P w (hs hw)
  have hπ (w) (hw : w ∈ W) : t (F (P.map (σ w))) = τ ^ N := by
    rw [h.comm,P.equation _ (ball_subset_closedBall hw.2),
      prod_cartesianFibre _ hw.1,mul_div_cancel₀ _ P.a_ne]
  have hn (w) (hw : w ∈ W) : basePartial (fun y : U => t y) (F ∘ P.map) (σ w) ≠ 0 := by
    rw [h.derivative P hτ w hw]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr h.pos.ne') (pow_ne_zero _ hτ))
      (verticalDerivative_ne_zero P.a_ne _ hw.1)
  let D : GraphChart M U t n (τ ^ N) := ⟨P.p,P.q,Nat.succ.inj P.dim,F ∘ P.map,
    V,hV,hi,hp,contDiffOn_parametrized_base ht hp,W,isOpen_independentDomain _ _ _,
    σ,differentiableOn_cartesianFibre _ _ _,hm,fun _ _ => rfl,hπ,hn⟩
  exact ⟨D,z,hz,rfl⟩

theorem graph_cover (ht : ContMDiff 𝓘(ℂ,G) 𝓘(ℂ) ω t) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ y ∈ ((fun x : U => t x) ⁻¹' {s}),
      ∃ D : GraphChart M U t n s, y ∈ (D.f ∘ D.σ) '' D.U := by
  obtain ⟨C,hC,hcov⟩ := S.model.finite_cover
  obtain ⟨δ,hδ,hroot⟩ := small_pow_roots h.pos (hcov.and (h.onto.and self_mem_nhdsWithin))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hδ)] with s hs hsmall
  obtain ⟨τ,rfl,hτ,ho,hτ0⟩ := hroot s (norm_pos_iff.mpr hs) (mem_ball_zero_iff.mp hsmall)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := ho hy
  obtain ⟨c,hc,hxc⟩ := mem_iUnion₂.mp (hτ hx)
  have hmem : x ∈ S.model.fibre τ ∩ c.core := ⟨hx,hxc⟩
  rw [S.model.core_eq_cartesian_image (hC c hc) hτ0] at hmem
  obtain ⟨P,V,_,hm,rfl⟩ := hC c hc
  obtain ⟨z,hz,rfl⟩ := hmem
  exact h.graph ht hτ0 P (independentBox_subset_independentDomain _ _
    (div_ne_zero hτ0 P.a_ne) hz)

variable [MeasurableSpace U] [BorelSpace U]

theorem unique (B : Modification M U t (n + 1)) (Ω : CanonicalForm M U t (n + 1))
    (ht : ContMDiff 𝓘(ℂ,G) 𝓘(ℂ) ω t)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact ((fun y : U => t y) ⁻¹' closedBall 0 ρ)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃! μ : Measure U, Ω.IsVolumeAt s μ := by
  obtain ⟨ρ,hρ,hk⟩ := hp
  filter_upwards [h.graph_cover ht,mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds (0 : ℂ) hρ)] with s hs hρs
  have hc : IsClosed ((fun y : U => t y) ⁻¹' {s}) :=
    isClosed_singleton.preimage (ht.continuous.comp continuous_subtypeVal)
  have hK := hk.of_isClosed_subset hc (preimage_mono (singleton_subset_iff.mpr hρs))
  exact Ω.exists_volumeAt ht hK (Ω.graph_atlas (B.graph_inverse ht.continuous) hs)

end Cover

end UniformSkoda.Descent
