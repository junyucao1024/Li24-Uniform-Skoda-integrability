module

public import UniformSkoda.Kummer.Model
public import UniformSkoda.Kummer.Order

/-!
# Removing multiplicities in the analytic estimate

This is the second half of the reduction used here for Li, §3.2. From a
proper normal crossings model with arbitrary multiplicities we construct a
finite base change and a proper space with open local product charts.
Its nonzero fibres project bijectively to the original ones. Neither a
base-change degree nor compatibility of the crossing sets is given as data.
-/

public section
noncomputable section

open Set Metric Filter Topology

namespace UniformSkoda

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X]
  {π : X → ℂ}

/-- Uniformizing reduction for a normal crossings family. The space and
charts in the conclusion are the explicit branch completion and power
maps, respectively. -/
theorem exists_reduced_atlas (hπ : Continuous π)
    (hp : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (π ⁻¹' closedBall 0 ρ))
    (hconn : ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsPreconnected (π ⁻¹' {t}))
    (s : Set (MonomialChart π)) (hc : ∀ x, π x = 0 → ∃ d ∈ s, d.c.map 0 = x)
    (ht : MonomialChart.Compatible s) :
    ∃ R : Ramification π, R.atlas = s ∧
      ∃ M : Model R.Space, M.π = R.base ∧ M.atlas = R.charts ∧
        (∀ x, π (R.down x) = M.π x ^ R.N) ∧
        ∀ τ : ℂ, τ ≠ 0 → BijOn R.down (M.fibre τ) (π ⁻¹' {τ ^ R.N}) := by
  have hk : IsCompact (π ⁻¹' {0}) := by
    obtain ⟨ρ, hρ, h⟩ := hp
    exact h.of_isClosed_subset (isClosed_singleton.preimage hπ)
      (preimage_mono (singleton_subset_iff.mpr (mem_closedBall_self hρ.le)))
  obtain ⟨R, rfl⟩ := MonomialChart.exists_ramification s hk hc ht
  obtain ⟨Z, hZ⟩ := MonomialChart.exists_crossings _ ht
  exact ⟨R, rfl, R.model hπ hp hconn hc Z hZ, rfl, rfl, R.equation hπ, fun τ hτ =>
    ⟨R.mapsTo_down hπ τ, R.injOn_down hπ hτ, R.surjOn_down hτ⟩⟩

end UniformSkoda
