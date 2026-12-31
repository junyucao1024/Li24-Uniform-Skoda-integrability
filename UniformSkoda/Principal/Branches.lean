module

public import UniformSkoda.Principal.Generator
public import UniformSkoda.Principal.Order
import Mathlib.Tactic

/-!
# Orders on the coordinate hypersurfaces of the last blowup

Use the locally finite hypersurface family itself. No global ordering
of the local coordinates is required. A prime coordinate at a nearby
point does not divide the other coordinates, even when they are units.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Principal

open Manifold IsManifold TopologicalSpace
open scoped Manifold ContDiff

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : AnalyticManifold.{u} ℂ E} {n : ℕ} {π : X → ℂ}
  {J : AnalyticManifold.IdealSheaf X}
  {H : HypersurfaceFamily X} {ψ : E ≃L[ℂ] (Fin n → ℂ)}
  {x : X} {e : OpenPartialHomeomorph X E} {c : {i // x ∈ H.hyp i} → Fin n}

/-- The factorization supplied by principalization at one point. -/
@[expose] def Factored (J : AnalyticManifold.IdealSheaf X)
    (H : HypersurfaceFamily X) (x : X) : Prop :=
  ∃ (s : Finset H.ι) (a : H.ι → ℕ), (∀ i ∈ s, x ∈ H.hyp i) ∧
    J.stalkIdeal x = ∏ i ∈ s, vanishingStalk (𝕜 := ℂ) (E := E) (H.hyp i) x ^ a i

/-- The multiplicity of the component at a point, defined without its
local coordinate. -/
@[expose] def locus (J : AnalyticManifold.IdealSheaf X)
    (H : HypersurfaceFamily X) (a : H.ι × ℕ) : Set X :=
  {y | y ∈ H.hyp a.1 ∧ 0 < a.2 ∧
    Exact (J.stalkIdeal y) (vanishingStalk (𝕜 := ℂ) (E := E) (H.hyp a.1) y) a.2}

theorem component_ideal (hH : H.IsSnc ψ) (he : H.IsSncChartAt ψ e x c)
    (i : {i // x ∈ H.hyp i}) {y : X} (hy : y ∈ e.source) (hi : y ∈ H.hyp i.val) :
    vanishingStalk (𝕜 := ℂ) (E := E) (H.hyp i.val) y =
      Ideal.span {coord E ψ e he.1 hy (c i)} := by
  ext z
  rw [he.mem_vanishingStalk_hyp_iff hH i hy hi,Ideal.mem_span_singleton]

theorem factorization (hH : H.IsSnc ψ) (he : H.IsSncChartAt ψ e x c)
    [Fintype {i // x ∈ H.hyp i}] (hj : Factored J H x) :
    ∃ a : {i // x ∈ H.hyp i} → ℕ, J.stalkIdeal x =
      Ideal.span {∏ i, coord E ψ e he.1 he.mem_source (c i) ^ a i} := by
  obtain ⟨s,a,hs,hj⟩ := hj
  refine ⟨fun i => if i.val ∈ s then a i.val else 0,?_⟩
  rw [hj,extend_product s hs,← Ideal.prod_span_singleton]
  apply Finset.prod_congr rfl
  intro i _
  rw [component_ideal hH he i he.mem_source i.property,Ideal.span_singleton_pow]

theorem order_in_chart (hH : H.IsSnc ψ) (he : H.IsSncChartAt ψ e x c)
    [Fintype {i // x ∈ H.hyp i}] {y : X} (hy : y ∈ e.source)
    (a : {i // x ∈ H.hyp i} → ℕ)
    (hj : J.stalkIdeal y = Ideal.span {∏ i, coord E ψ e he.1 hy (c i) ^ a i})
    (i : {i // x ∈ H.hyp i}) (hi : y ∈ H.hyp i.val) :
    Exact (J.stalkIdeal y) (vanishingStalk (𝕜 := ℂ) (E := E) (H.hyp i.val) y) (a i) := by
  have := isDomain_stalk ψ he.1 hy
  have h0 := (he.mem_iff i hy).mp hi
  rw [hj,component_ideal hH he i hy hi]
  exact exact_product (fun j => coord E ψ e he.1 hy (c j)) a i
    (prime_coord_of_eq_zero e he.1 hy h0) fun j hj =>
      not_coord_dvd_coord_of_ne e he.1 hy h0 (fun h => hj (he.injective h.symm))

/-- Local finiteness rules out every component missing the centre in a
single neighbourhood. -/
theorem only_through (hH : H.IsSnc ψ) (x : X) :
    ∀ᶠ y in 𝓝 x, ∀ j, y ∈ H.hyp j → x ∈ H.hyp j := by
  obtain ⟨U,hu,hf⟩ := hH.locallyFinite x
  let s := hf.toFinset.filter fun j => x ∉ H.hyp j
  have ho : IsOpen (⋂ j ∈ s, (H.hyp j)ᶜ) :=
    isOpen_biInter_finset fun j _ => (hH.1 j).isClosed.isOpen_compl
  have hx : x ∈ ⋂ j ∈ s, (H.hyp j)ᶜ :=
    mem_iInter₂.mpr fun _ hj => (Finset.mem_filter.mp hj).2
  filter_upwards [hu,ho.mem_nhds hx] with y hy h j hj
  by_contra hn
  exact mem_iInter₂.mp h j (Finset.mem_filter.mpr
    ⟨hf.mem_toFinset.mpr ⟨y,hj,hy⟩,hn⟩) hj

end UniformSkoda.Principal
