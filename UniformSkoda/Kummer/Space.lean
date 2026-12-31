module

public import UniformSkoda.Kummer.Cover

/-!
# Global base change with separated local branches

We retain the graph completion for all power charts of a fixed degree.
Projection to the original space is proper over a small disc and a
bijection on each nonzero fibre. The latter fact, combined with continuity
of the inverse on the graph, preserves connectedness of the fibres.
-/

public section
noncomputable section

open Set Filter Topology Metric

namespace UniformSkoda

variable {X : Type*} [TopologicalSpace X] {π : X → ℂ}

/-- A collection of monomial coordinates with a common ramification
degree. The degree will be obtained from compactness and vanishing order. -/
structure Ramification (π : X → ℂ) where
  /-- Base-change degree. -/
  N : ℕ
  pos : 0 < N
  /-- The coordinates used on the original total space. -/
  atlas : Set (MonomialChart π)
  dvd : ∀ d ∈ atlas, ∀ i, d.m i ∣ N

namespace Ramification

variable (R : Ramification π)

/-- All phases over all charts in the atlas. -/
@[expose] def covers : Set (Branches.Cover (puncturedChange π R.N)) :=
  {c | ∃ k : Kummer π R.N, k.d ∈ R.atlas ∧ k.cover = c}

/-- The separated space of the finite base change. -/
abbrev Space := Branches.Space R.covers

theorem cover_mem {k : Kummer π R.N} (hk : k.d ∈ R.atlas) : k.cover ∈ R.covers :=
  ⟨k, hk, rfl⟩

/-- Projection to the original total space. -/
@[expose] def down (x : R.Space) : X := (Branches.proj R.covers x).1

/-- Parameter on the base-changed family. -/
@[expose] def base (x : R.Space) : ℂ := (Branches.proj R.covers x).2

@[fun_prop] theorem continuous_down : Continuous R.down :=
  continuous_fst.comp (Branches.continuous_proj _)

@[fun_prop] theorem continuous_base : Continuous R.base :=
  continuous_snd.comp (Branches.continuous_proj _)

/-- The power equation persists at the central fibre by closedness. -/
theorem equation (hπ : Continuous π) (x : R.Space) : π (R.down x) = R.base x ^ R.N := by
  have h := isClosed_eq (hπ.comp (continuous_fst (Y := ℂ))) (continuous_snd.pow R.N)
  exact closure_minimal (fun _ (hx : _ ∈ puncturedChange π R.N) => hx.2) h
    (Branches.proj_mem_closure R.covers x)

/-- Compactness over a smaller closed disc after the base change. -/
theorem proper (hπ : Continuous π) (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (π ⁻¹' closedBall 0 ρ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (R.base ⁻¹' closedBall 0 ρ) := by
  obtain ⟨ρ, hρ, h⟩ := hp
  let r := min ρ 1
  have hr : 0 < r := lt_min hρ zero_lt_one
  have hK := Branches.isCompact_preimage R.covers (h.prod (isCompact_closedBall (0 : ℂ) r))
  refine ⟨r, hr, hK.of_isClosed_subset (isClosed_closedBall.preimage R.continuous_base) ?_⟩
  intro x hx
  refine ⟨?_, hx⟩
  change π (R.down x) ∈ closedBall 0 ρ
  have hxr := mem_closedBall_zero_iff.mp (show R.base x ∈ closedBall 0 r from hx)
  rw [mem_closedBall_zero_iff, R.equation hπ, norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (hxr.trans (min_le_right _ _))
    R.pos.ne').trans (hxr.trans (min_le_left _ _))

theorem fibre_eq (hπ : Continuous π) (τ : ℂ) :
    R.base ⁻¹' {τ} = Branches.proj R.covers ⁻¹' ((fun x => (x, τ)) '' (π ⁻¹' {τ ^ R.N})) := by
  ext x
  constructor
  · intro hx
    have h : R.base x = τ := hx
    exact ⟨R.down x, (R.equation hπ x).trans (congrArg (· ^ R.N) h), Prod.ext rfl h.symm⟩
  · rintro ⟨_, _, he⟩
    exact (congrArg Prod.snd he).symm

theorem mapsTo_down (hπ : Continuous π) (τ : ℂ) :
    MapsTo R.down (R.base ⁻¹' {τ}) (π ⁻¹' {τ ^ R.N}) :=
  fun x hx => (R.equation hπ x).trans (congrArg (· ^ R.N) (show R.base x = τ from hx))

theorem surjOn_down {τ : ℂ} (hτ : τ ≠ 0) :
    SurjOn R.down (R.base ⁻¹' {τ}) (π ⁻¹' {τ ^ R.N}) := by
  intro x hx
  have h : (x, τ) ∈ puncturedChange π R.N := ⟨hτ, hx⟩
  exact ⟨⟨_, subset_closure (mem_image_of_mem (Branches.graph R.covers) h)⟩, rfl, rfl⟩

theorem injOn_down [T2Space X] (hπ : Continuous π) {τ : ℂ} (hτ : τ ≠ 0) :
    InjOn R.down (R.base ⁻¹' {τ}) := by
  have hmem (x : R.Space) (hx : R.base x = τ) :
      x ∈ Branches.proj R.covers ⁻¹' puncturedChange π R.N :=
    ⟨fun h => hτ (hx.symm.trans h), R.equation hπ x⟩
  intro x hx y hy he
  exact Branches.proj_injOn _ (hmem _ hx) (hmem _ hy)
    (Prod.ext he ((show R.base x = τ from hx).trans (show R.base y = τ from hy).symm))

theorem connected_fibre [T2Space X] (hπ : Continuous π) {τ : ℂ} (hτ : τ ≠ 0)
    (h : IsPreconnected (π ⁻¹' {τ ^ R.N})) : IsPreconnected (R.base ⁻¹' {τ}) := by
  rw [R.fibre_eq hπ]
  apply Branches.isPreconnected_preimage _ (h.image _ (continuous_id.prodMk
    continuous_const).continuousOn)
  rintro _ ⟨_, hx, rfl⟩
  exact ⟨hτ, hx⟩

theorem tendsto_pow : Tendsto (fun z : ℂ => z ^ R.N) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [id_eq, zero_pow R.pos.ne'] using
      ((continuousAt_id (x := (0 : ℂ))).tendsto.pow R.N).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact pow_ne_zero _ hz

theorem connected [T2Space X] (hπ : Continuous π)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsPreconnected (π ⁻¹' {t})) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℂ), IsPreconnected (R.base ⁻¹' {τ}) := by
  filter_upwards [self_mem_nhdsWithin, R.tendsto_pow.eventually h] with τ hτ h'
  exact R.connected_fibre hπ hτ h'

end Ramification
end UniformSkoda
