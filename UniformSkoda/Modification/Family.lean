module

public import UniformSkoda.Modification.Amplify
public import UniformSkoda.Modification.Pullback

/-!
# Smooth families with labelled multiplicities

The same input accommodates the original reduced family, the ordinary
blowup and a principalization. We only retain a neighbourhood of the
compact central fibre at each subsequent step.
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

/-- The topological and metric data of the family. The local equations
are supplied by actual charts below. -/
structure Ground (E X I : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] (d : ℕ) where
  π : X → ℂ
  continuous : Continuous π
  proper : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (π ⁻¹' Metric.closedBall 0 ρ)
  connected : ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsPreconnected (π ⁻¹' {t})
  C : I → Set X
  m : I → ℕ
  pos : ∀ i, 0 < m i
  K : Background E X
  cover : ∀ x, π x = 0 → x ∈ K.domain

namespace Ground

variable (S : Ground E X I d)

@[expose] def fibre (s : ℂ) := S.π ⁻¹' {s}

theorem compact : IsCompact (S.fibre 0) := by
  obtain ⟨r,hr,h⟩ := S.proper
  exact h.of_isClosed_subset (isClosed_singleton.preimage S.continuous)
    fun _ hx => show S.π _ ∈ Metric.closedBall 0 r by
      rw [show S.π _ = 0 from hx]
      exact Metric.mem_closedBall_self hr.le

/-- A fixed system of local coordinates and the equations it defines.
The domain is allowed to be smaller than the coordinate chart. -/
structure Piece where
  e : OpenPartialHomeomorph X (Disc d)
  U : Set X
  isOpen : IsOpen U
  source : U ⊆ e.source
  hol : ∀ x ∈ U, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Disc d) ω e x
  inverse : ∀ x ∈ U, ContMDiffAt 𝓘(ℂ,Disc d) 𝓘(ℂ,E) ω e.symm (e x)
  J : Finset (Fin d)
  label : J ↪ I
  a : X → ℂ
  scalar : ∀ x ∈ U, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω a x
  nz : ∀ x ∈ U, a x ≠ 0
  equation : ∀ x ∈ U, S.π x = a x * ∏ j : J, e x j ^ S.m (label j)
  labels : ∀ x ∈ U, ∀ i, x ∈ S.C i ↔ ∃ j : J, label j = i ∧ e x j = 0
  V : Snc.Frame X
  frame : V ∈ S.K.frames
  maps : U ⊆ V.domain

@[expose] def Normal : Prop := ∀ x ∈ S.fibre 0, ∃ P : S.Piece, x ∈ P.U

theorem piece_of_germ {x : X} (hx : x ∈ S.fibre 0)
    (e : OpenPartialHomeomorph X (Disc d)) (hs : x ∈ e.source)
    (he : ∀ y ∈ e.source, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Disc d) ω e y)
    (hi : ∀ y ∈ e.source, ContMDiffAt 𝓘(ℂ,Disc d) 𝓘(ℂ,E) ω e.symm (e y))
    (J : Finset (Fin d)) (l : J ↪ I) (a : X → ℂ)
    (ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω a x) (hn : a x ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x, S.π y = a y * ∏ j : J, e y j ^ S.m (l j) ∧
      ∀ i, y ∈ S.C i ↔ ∃ j : J, l j = i ∧ e y j = 0) :
    ∃ P : S.Piece, x ∈ P.U := by
  obtain ⟨V,hv,hm⟩ := S.cover _ hx
  have h := (contMDiffAt_iff_contDiffAt.mp
    (ha.comp_of_eq (hi _ hs) (e.left_inv hs))).analyticAt
  have h' : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω a y := by
    filter_upwards [e.open_source.mem_nhds hs,
      (e.continuousAt hs).eventually h.eventually_analyticAt] with y hy h'
    apply (h'.contDiffAt.contMDiffAt.comp y (he _ hy)).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    simp [e.left_inv hz]
  obtain ⟨U,hu,ho,hxu⟩ := eventually_nhds_iff.mp
    ((e.open_source.eventually_mem hs).and ((V.isOpen.eventually_mem hm).and
      ((ha.continuousAt.eventually_ne hn).and (h'.and hg))))
  exact ⟨⟨e,U,ho,fun _ hy => (hu _ hy).1,fun _ hy => he _ (hu _ hy).1,
    fun _ hy => hi _ (hu _ hy).1,J,l,a,fun _ hy => (hu _ hy).2.2.2.1,
    fun _ hy => (hu _ hy).2.2.1,fun _ hy => (hu _ hy).2.2.2.2.1,
    fun _ hy => (hu _ hy).2.2.2.2.2,V,hv,fun _ hy => (hu _ hy).2.1⟩,hxu⟩

theorem normal_of_weighted {Y : Type*} [MetricSpace Y] [ChartedSpace (Disc d) Y]
    (R : Ground (Disc d) Y I d)
    (h : ∀ x ∈ R.fibre 0, WeightedAt d R.π R.C R.m x) : R.Normal := by
  intro x hx
  obtain ⟨e,he,hs,_,J,l,u,hu,hn,hg⟩ := h x hx
  exact R.piece_of_germ hx e hs (fun _ hy => contMDiffAt_of_mem_maximalAtlas he hy)
    (fun _ hy => contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hy)) J l u hu hn hg

/-- Reuse the SNC charts in any normed model for the total space. -/
theorem normal_of_simple (ψ : E ≃L[ℂ] Disc d) (hm : ∀ i, S.m i = 1)
    (h : ∀ x ∈ S.fibre 0, Snc.SimpleAt ψ S.π S.C x) : S.Normal := by
  intro x hx
  obtain ⟨e,he,hs,J,l,u,_,hu,hn,hg⟩ := h x hx
  let f := e.trans ψ.toHomeomorph.toOpenPartialHomeomorph
  refine S.piece_of_germ hx f ⟨hs,trivial⟩ ?_ ?_ J l u hu hn ?_
  · intro y hy
    exact ψ.contDiff.contDiffAt.contMDiffAt.comp y
      (show ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω e y from
        contMDiffAt_of_mem_maximalAtlas he hy.1)
  · intro y hy
    exact (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hy.1)).comp_of_eq
      ψ.symm.contDiff.contDiffAt.contMDiffAt (ψ.symm_apply_apply _)
  filter_upwards [hg] with y hy
  simp only [hm,pow_one]
  exact hy

end Ground

end UniformSkoda.Toroidal
