module

public import UniformSkoda.Modification.Coordinates

/-!
# Smooth rows supported in prescribed coordinate neighbourhoods

The compact support is taken in the total space. When another frame is
absent, its row vanishes in a whole neighbourhood, so that no extension
of a transition function across its boundary is needed.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open IsManifold UniformSkoda.TestFunction
open scoped ContDiff Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]


open Metric

structure Cutoff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    (U : Set X) where
  ρ : X → ℂ
  continuous : Continuous ρ
  off : ∀ x ∉ U, ρ =ᶠ[𝓝 x] fun _ => 0
  smooth : ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (g : H → X) (z : H), ContMDiffAt 𝓘(ℂ,H) 𝓘(ℂ,E) ω g z →
      ContDiffAt ℝ ∞ (ρ ∘ g) z

namespace Cutoff

variable {U : Set X}

theorem active (b : Cutoff E U) {x} (h : b.ρ x ≠ 0) : x ∈ U :=
  by_contra fun hn => h (b.off x hn).eq_of_nhds

theorem exists_one [T2Space X] {d : ℕ} (e : OpenPartialHomeomorph X (Disc d))
    (ho : IsOpen U) (hs : U ⊆ e.source)
    (he : ∀ y ∈ U, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Disc d) ω e y)
    {x : X} (hx : x ∈ U) : ∃ b : Cutoff E U, b.ρ x = 1 := by
  have hn := (e.isOpen_image_of_subset_source ho hs).mem_nhds (mem_image_of_mem e hx)
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp hn
  let b : ContDiffBump (e x) := ⟨r / 2,r,half_pos hr,half_lt_self hr⟩
  let T := e.symm '' closedBall (e x) r
  have ht : closedBall (e x) r ⊆ e.target := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := hu hz
    exact e.map_source (hs hy)
  have hc : IsCompact T :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono ht)
  have hU : T ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hu hz
    rwa [e.left_inv (hs hy)]
  let ρ := e.source.indicator (fun y => (b (e y) : ℂ))
  have hρ : ∀ y ∈ U, ρ y = (b (e y) : ℂ) := fun _ hy => indicator_of_mem (hs hy) _
  have off : ∀ y ∉ U, ρ =ᶠ[𝓝 y] fun _ => 0 := by
    intro y hy
    filter_upwards [hc.isClosed.isOpen_compl.eventually_mem (mt (@hU y) hy)] with z hz
    by_cases h : z ∈ e.source
    · dsimp [ρ]
      rw [indicator_of_mem h, b.zero_of_le_dist, Complex.ofReal_zero]
      by_contra! hl
      exact hz ⟨e z,mem_closedBall.mpr hl.le,e.left_inv h⟩
    exact indicator_of_notMem h _
  refine ⟨⟨ρ,?_,off,?_⟩,?_⟩
  · rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ U
    · apply (Complex.continuous_ofReal.continuousAt.comp
        (b.continuous.continuousAt.comp (e.continuousAt (hs hy)))).congr_of_eventuallyEq
      exact (ho.eventually_mem hy).mono hρ
    exact continuousAt_const.congr_of_eventuallyEq (off _ hy)
  · intro H _ _ g z hg
    by_cases hy : g z ∈ U
    · have ha := (contMDiffAt_iff_contDiffAt.mp ((he _ hy).comp z hg)).analyticAt
      apply (Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (b.contDiffAt.comp z (ha.contDiffAt.restrict_scalars ℝ))).congr_of_eventuallyEq
      filter_upwards [hg.continuousAt.eventually (ho.eventually_mem hy)] with w hw
      exact hρ _ hw
    exact contDiffAt_const.congr_of_eventuallyEq ((off _ hy).comp_tendsto hg.continuousAt)
  · change ρ x = 1
    rw [hρ x hx,b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le),
      Complex.ofReal_one]

end Cutoff

end UniformSkoda.Toroidal
