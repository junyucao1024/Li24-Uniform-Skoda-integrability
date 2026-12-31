module

public import UniformSkoda.Modification.Prepare
public import UniformSkoda.WeightedGraphVolume

/-!
# One projective modification and finite change of parameter

The weighted and reduced steps will both be used. The new background is
built on a neighbourhood of the compact central fibre. The pullback
retains the supremum because every small punctured fibre maps onto the
entire original fibre.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open IsManifold UniformSkoda.TestFunction
open scoped ContDiff Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MetricSpace X] [ChartedSpace E X]
  {I : Type*} {d : ℕ}


open Metric

/-- A compact tube over a sufficiently small closed disc, contained in
a prescribed neighbourhood of the central fibre. -/
theorem small_tube {X : Type*} [TopologicalSpace X] {π : X → ℂ} (hπ : Continuous π)
    (h : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (π ⁻¹' closedBall 0 ρ)) {U : Set X}
    (ho : IsOpen U) (hu : π ⁻¹' {0} ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ IsCompact (π ⁻¹' closedBall 0 δ) ∧
      π ⁻¹' closedBall 0 δ ⊆ U := by
  obtain ⟨ρ,hρ,hk⟩ := h
  have hc := ((hk.diff ho).image hπ).isClosed
  have hn : 0 ∈ (π '' (π ⁻¹' closedBall 0 ρ \ U))ᶜ :=
    fun ⟨_,hx,he⟩ => hx.2 (hu he)
  obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (hc.isOpen_compl.mem_nhds hn)
  let r := min δ (min ρ 1)
  have hr : r ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have he := preimage_mono (f := π) (closedBall_subset_closedBall (x := 0) hr)
  refine ⟨r,lt_min hδ (lt_min hρ one_pos),(min_le_right _ _).trans (min_le_right _ _),
    hk.of_isClosed_subset (isClosed_closedBall.preimage hπ) he,?_⟩
  intro x hx
  by_contra hh
  exact hsub (closedBall_subset_closedBall (min_le_left _ _) hx) ⟨x,⟨he hx,hh⟩,rfl⟩

theorem eventually_inside {X : Type*} [TopologicalSpace X] {π : X → ℂ} (hπ : Continuous π)
    (h : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (π ⁻¹' closedBall 0 ρ)) {U : Set X}
    (ho : IsOpen U) (hu : π ⁻¹' {0} ⊆ U) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), π ⁻¹' {t} ⊆ U := by
  obtain ⟨δ,hδ,_,_,hd⟩ := small_tube hπ h ho hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hδ)] with t ht
  exact (preimage_mono (singleton_subset_iff.mpr ht)).trans hd

theorem positive_length : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < logLength s := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos)] with s hs h
  exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hs) (mem_ball_zero_iff.mp h))

namespace Ground.Prepared

variable {S : Ground E X I d} [Fintype I] (R : S.Prepared)
  {M : ℕ} (D : Cells S.weight M)

theorem inside : S.fibre 0 ⊆ R.frames.domain := fun x hx => R.cover x hx

theorem proper :
    ∃ δ : ℝ, 0 < δ ∧ IsCompact (R.frames.base D ⁻¹' closedBall 0 δ) := by
  obtain ⟨δ,hδ,hd,hk,hu⟩ := small_tube S.continuous S.proper R.frames.open_domain R.inside
  exact ⟨δ,hδ,R.frames.proper D hd hk hu⟩

include D in
theorem near :
    ∀ᶠ τ in 𝓝[≠] (0 : ℂ), S.fibre (τ ^ M) ⊆ R.frames.domain :=
  (tendsto_pow_punctured D.pos).eventually
    (eventually_inside S.continuous S.proper R.frames.open_domain R.inside)

theorem connected :
    ∀ᶠ τ in 𝓝[≠] (0 : ℂ), IsPreconnected (R.frames.base D ⁻¹' {τ}) := by
  filter_upwards [self_mem_nhdsWithin,R.near D,
    (tendsto_pow_punctured D.pos).eventually S.connected] with τ hτ hd hc
  exact R.frames.connected D hτ hd hc

theorem onto : ∀ᶠ τ in 𝓝[≠] (0 : ℂ),
    R.frames.down D '' (R.frames.base D ⁻¹' {τ}) = S.fibre (τ ^ M) := by
  filter_upwards [self_mem_nhdsWithin,R.near D] with τ hτ hd
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ((R.frames.fibreIso D hτ hd) ⟨y,hy⟩).property
  intro hx
  obtain ⟨q,hq⟩ := (R.frames.fibreIso D hτ hd).surjective ⟨x,hx⟩
  exact ⟨q.val,q.property,congrArg Subtype.val hq⟩

theorem metric :
    letI := R.atlas.charted D
    ∃ H : Background (Disc d) (R.frames.Space D),
      R.frames.base D ⁻¹' {0} ⊆ H.domain ∧ Dominates S.K H (R.frames.down D) := by
  let := R.atlas.charted D
  apply R.link.background
  obtain ⟨δ,hδ,hk⟩ := R.proper D
  exact hk.of_isClosed_subset (isClosed_singleton.preimage (R.frames.continuous_base D))
    (preimage_mono (singleton_subset_iff.mpr (mem_closedBall_self hδ.le)))

@[expose] def lift :
    letI := R.atlas.charted D
    Ground (Disc d) (R.frames.Space D) (R.frames.Label D) d := by
  let := R.atlas.charted D
  exact {
    π := R.frames.base D
    continuous := R.frames.continuous_base D
    proper := R.proper D
    connected := R.connected D
    C := R.frames.component D
    m := R.frames.mult D
    pos := R.frames.positive D
    K := (R.metric D).choose
    cover := fun _ hx => (R.metric D).choose_spec.1 hx }

theorem normal :
    letI := R.atlas.charted D
    (R.lift D).Normal := by
  let := R.atlas.charted D
  exact Ground.normal_of_weighted _ fun q _ => R.atlas.weighted D q

theorem dominates :
    letI := R.atlas.charted D
    Dominates S.K (R.lift D).K (R.frames.down D) :=
  (R.metric D).choose_spec.2

theorem pullback :
    letI := R.atlas.charted D
    ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ∀ u, S.K.Normalized (S.fibre (τ ^ M)) (τ ^ M) u →
      (R.lift D).K.Normalized ((R.lift D).fibre τ) τ (u ∘ R.frames.down D) := by
  let := R.atlas.charted D
  filter_upwards [R.onto D,positive_length] with τ he hl
  exact fun _ hu => (R.dominates D).pullback (R.frames.continuous_down D) he D.pos hl hu

end Ground.Prepared

end UniformSkoda.Toroidal
