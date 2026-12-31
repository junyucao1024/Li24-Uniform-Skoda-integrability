module

public import Hironaka.Manifold.FiniteSuccession.Restrict.Restrict
public import Mathlib.Analysis.Complex.Basic
import Hironaka.Manifold.Submanifold.Manifold

/-!
# Local analytic inverses on the punctured family

An adapted chart gives an ambient holomorphic retraction onto a smooth
subspace by projecting away its normal coordinates. This retraction composes
with the local inverses on both sides of the embedded resolution. For a
proper map with a singleton fibre it gives an analytic extension of the
inverse on the image near that fibre.
-/

public section

open Manifold Set Filter
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Reduction

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace E M] [ChartedSpace F N] [ChartedSpace G P]

/-- The germ of `f` at `x` has a holomorphic left inverse on the ambient
space at `f x`. -/
@[expose] def HasAnalyticLeftInverseAt (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace E M] [ChartedSpace F N]
    (f : M → N) (x : M) : Prop :=
  ∃ g : N → M, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ω g (f x) ∧
    ∀ᶠ y in 𝓝 x, g (f y) = y

/-- The composition of two such germs has the same property. -/
theorem HasAnalyticLeftInverseAt.comp {f : M → N} {g : N → P} {x : M}
    (hg : HasAnalyticLeftInverseAt F G g (f x)) (hf : HasAnalyticLeftInverseAt E F f x)
    (hc : ContinuousAt f x) : HasAnalyticLeftInverseAt E G (g ∘ f) x := by
  obtain ⟨u, hu, huf⟩ := hf
  obtain ⟨v, hv, hvg⟩ := hg
  refine ⟨u ∘ v, hu.comp_of_eq hv hvg.self_of_nhds, ?_⟩
  filter_upwards [huf, hc.eventually hvg] with y hy hy'
  simp only [Function.comp_apply, hy', hy]

/-- A local analytic diffeomorphism has an analytic left inverse. -/
theorem HasAnalyticLeftInverseAt.of_localDiffeomorph {f : M → N} {x : M}
    (h : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω f x) :
    HasAnalyticLeftInverseAt E F f x :=
  ⟨h.localInverse, h.contMDiffOn_localInverse.contMDiffAt
    (h.localInverse_open_source.mem_nhds h.localInverse_mem_source),
    h.localInverse_eventuallyEq_left⟩

/-- The inverse extends holomorphically to the ambient manifold near a
singleton fibre of a proper map. -/
theorem HasAnalyticLeftInverseAt.inverse_near_image {f : M → N} {x : M}
    (h : HasAnalyticLeftInverseAt E F f x) (hp : IsProperMap f)
    (hi : ∀ y, f y = f x → y = x) :
    ∃ g : N → M, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ω g (f x) ∧
      ∀ᶠ z in 𝓝 (f x), ∀ y, f y = z → g z = y := by
  obtain ⟨g, hg, hgf⟩ := h
  obtain ⟨V, hV, ho, hx⟩ := eventually_nhds_iff.mp hgf
  have hn : f x ∈ (f '' Vᶜ)ᶜ := by
    rintro ⟨y, hy, he⟩
    exact hy ((hi y he).symm ▸ hx)
  refine ⟨g, hg, ?_⟩
  filter_upwards [(hp.isClosedMap _ ho.isClosed_compl).isOpen_compl.mem_nhds hn] with z hz y hy
  subst z
  apply hV
  by_contra hn
  exact hz ⟨y, hn, rfl⟩

/-- Projection in an adapted chart is a holomorphic retraction of the
ambient manifold onto the closed submanifold near each point. -/
theorem analyticLeftInverseAt_inclusion [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℂ, E) ω M] {n c : ℕ} {ψ : E ≃L[ℂ] (Fin n → ℂ)} {Y : Set M}
    (hY : IsClosedSubmanifold ψ Y c) (y : hY.toAnalyticManifold) :
    HasAnalyticLeftInverseAt (Fin (n - c) → ℂ) E hY.inclusionMap y := by
  let _i := hY.chartedSpace
  obtain ⟨φ, σ, hyφ, hφ⟩ := hY.exists_adaptedChart y.val y.property
  let e := hφ.chartOn y.property
  have he := hφ.chartOn_mem_maximalAtlas' hY y.property
  have hmem : y ∈ e.source := hyφ
  let k : M → (Fin (n - c) → ℂ) := fun z => projCompl σ (ψ (φ z))
  have hk : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin (n - c) → ℂ) ω k y.val :=
    ((contDiff_projCompl σ).comp ψ.contDiff).contDiffAt.contMDiffAt.comp _
      (contMDiffAt_of_mem_maximalAtlas hφ.1 hyφ)
  refine ⟨e.symm ∘ k, ?_, ?_⟩
  · exact (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hmem)).comp y.val hk
  · filter_upwards [e.open_source.mem_nhds hmem] with z hz
    exact e.left_inv hz

end UniformSkoda.Reduction
