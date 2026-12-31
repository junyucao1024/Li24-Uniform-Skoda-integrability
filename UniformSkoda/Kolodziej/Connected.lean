module

public import UniformSkoda.Kolodziej.Iteration
import UniformSkoda.MongeAmpere.Local
import Mathlib.Tactic

/-!
# Connectedness follows from the hypotheses of Li 3.1

A locally constant function can be made arbitrarily negative on a
proper clopen set while keeping the maximum zero. By the Skoda bound
such a set would have zero mass, contrary to the volume equation.
-/

public section
noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open MeasureTheory Set Filter

namespace UniformSkoda.Kolodziej

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
  {Ω : KahlerForm n M} {φ : M → ℝ} {α A : ℝ}

private theorem clopen_potential {U : Set M} (hU : IsClopen U) (r : ℝ) :
    Ω.IsPotential (U.indicator (fun _ => r)) := by
  let ψ := U.indicator (fun _ => r)
  have h (x : M) : ψ =ᶠ[𝓝 x] (fun _ => ψ x) := by
    by_cases hx : x ∈ U
    · filter_upwards [hU.isOpen.eventually_mem hx] with y hy
      exact (indicator_of_mem hy _).trans (indicator_of_mem hx (fun _ => r)).symm
    · filter_upwards [hU.compl.isOpen.eventually_mem hx] with y hy
      exact (indicator_of_notMem hy _).trans (indicator_of_notMem hx _).symm
  refine ⟨fun x => contMDiffAt_const.congr_of_eventuallyEq (h x), ?_⟩
  intro x
  change (Ω x + mddbar n ψ x).IsPositive
  rw [MongeAmpere.mddbar_congr (h x), mddbar_const, Pi.zero_apply, add_zero]
  exact Ω.isPositive x

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- With a single global normalization, the estimate itself forces
connectedness for any finite full-support measure on a nonempty space. -/
theorem SkodaBound.connected [Nonempty M] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hb : SkodaBound Ω μ α A) (hα : 0 < α) (hA : 0 < A) : ConnectedSpace M := by
  refine connectedSpace_iff_clopen.mpr ⟨inferInstance, ?_⟩
  intro U hU
  rcases U.eq_empty_or_nonempty with he | hne
  · exact Or.inl he
  right
  by_contra hu
  obtain ⟨p, hp⟩ := nonempty_compl.mpr hu
  have hm : 0 < μ.real U := ENNReal.toReal_pos
    (hU.isOpen.measure_pos μ hne).ne' (measure_ne_top _ _)
  let u := Real.log (A / μ.real U + 1) / α
  have hpos : 0 < u := div_pos (Real.log_pos (lt_add_of_pos_left _ (div_pos hA hm))) hα
  let ψ := U.indicator (fun _ => -u - 1)
  have hψ : Ω.IsPotential ψ := clopen_potential hU _
  have hz : Normalized ψ := by
    refine ⟨⟨p, indicator_of_notMem hp _⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ U
    · rw [show ψ x = _ from indicator_of_mem hx (fun _ => -u - 1)]
      linarith
    · exact le_of_eq (indicator_of_notMem hx _)
  have hi : U ⊆ {x | ψ x < -u} := by
    intro x hx
    change ψ x < -u
    rw [show ψ x = _ from indicator_of_mem hx (fun _ => -u - 1)]
    linarith
  have hle := (measureReal_mono hi).trans
    (tail hα hA hψ.1.continuous.measurable (hb ψ hψ hz) u)
  rw [le_div_iff₀ (Real.exp_pos _), show α * u = _ from mul_div_cancel₀ _ hα.ne',
    Real.exp_log (by positivity), mul_add, mul_div_cancel₀ _ hm.ne', mul_one] at hle
  linarith

theorem Solves.connected [T2Space M] [CompactSpace M] (h : Solves Ω μ φ)
    (hα : 0 < α) (hA : 0 < A) (hb : SkodaBound Ω μ α A) : ConnectedSpace M := by
  have := h.probability
  have := h.openPos
  have := nonempty_of_isProbabilityMeasure μ
  exact hb.connected hα hA

end UniformSkoda.Kolodziej
