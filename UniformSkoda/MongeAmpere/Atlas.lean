module

public import UniformSkoda.MongeAmpere.Local
public import UniformSkoda.Reduction.Projective
import UniformSkoda.Reduction.Polynomial

/-!
# The analytic atlas of an embedded fibre

The chart parameters are recovered locally by a holomorphic function
of the normalized homogeneous coordinates. This gives holomorphic chart
transitions and also detects holomorphic maps from discs. We do not
require a particular cover or a preferred projective patch.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

variable {d n : ℕ} {M : Type*} [TopologicalSpace M] {j : M → Point d}
  {e e' : OpenPartialHomeomorph M (Space n)}

/-- A holomorphic parametrization with a local analytic left inverse in
projective coordinates. The condition only concerns the open target. -/
@[expose] def Adapted (j : M → Point d) (e : OpenPartialHomeomorph M (Space n)) : Prop :=
  ∀ z ∈ e.target, ∃ i, j (e.symm z) ∈ patch i ∧
    AnalyticAt ℂ (lift i ∘ j ∘ e.symm) z ∧
    ∃ g : Vec d → Space n, AnalyticAt ℂ g (lift i (j (e.symm z))) ∧
      ∀ᶠ w in 𝓝 z, g (lift i (j (e.symm w))) = w

section Source

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {y : V → Point d} {z : V} {i k : Fin d}

theorem analyticAt_rescale (hi : y z ∈ patch i) (hk : y z ∈ patch k)
    (ha : AnalyticAt ℂ (lift i ∘ y) z) :
    AnalyticAt ℂ (fun w => (lift i (y w) k)⁻¹) z := by
  have h : AnalyticAt ℂ (fun w => lift i (y w) k) z :=
    (ComplexPoint.analyticAt_proj k _).comp ha
  exact h.inv ((lift_ne_zero_iff hi).mpr hk)

theorem analyticAt_change_lift (hc : ContinuousAt y z) (hi : y z ∈ patch i)
    (ha : AnalyticAt ℂ (lift i ∘ y) z) (hk : y z ∈ patch k) :
    AnalyticAt ℂ (lift k ∘ y) z := by
  refine ((analyticAt_rescale hi hk ha).fun_smul ha).congr ?_
  filter_upwards [hc.eventually ((open_patch i).eventually_mem hi)] with w hw
  exact (change_lift k hw).symm

/-- The coordinate test also applies to analytic discs, without
choosing an extension of the inverse to a global map into the fibre. -/
theorem Adapted.coordinates (he : Adapted j e)
    {f : V → M} (hc : ContinuousAt f z) (hz : f z ∈ e.source)
    (ha : ∀ i, j (f z) ∈ patch i → AnalyticAt ℂ (lift i ∘ j ∘ f) z) :
    AnalyticAt ℂ (e ∘ f) z := by
  obtain ⟨i, hi, -, g, hg, hgi⟩ := he _ (e.map_source hz)
  rw [e.left_inv hz] at hi hg
  refine (hg.comp_of_eq (ha i hi) rfl).congr ?_
  have hfe : ContinuousAt (e ∘ f) z := (e.continuousAt hz).comp hc
  filter_upwards [hfe.eventually hgi, hc.eventually (e.eventually_left_inverse hz)] with w hw hw'
  exact (congrArg (fun p => g (lift i (j p))) hw').symm.trans hw

end Source

theorem Adapted.analytic_lift (he : Adapted j e) (hj : Continuous j)
    {z : Space n} (hz : z ∈ e.target) (i : Fin d) (hi : j (e.symm z) ∈ patch i) :
    AnalyticAt ℂ (lift i ∘ j ∘ e.symm) z := by
  obtain ⟨k, hk, ha, -⟩ := he z hz
  exact analyticAt_change_lift (hj.continuousAt.comp (e.symm.continuousAt hz)) hk ha hi

theorem Adapted.transition (he : Adapted j e) (he' : Adapted j e') (hj : Continuous j)
    {z : Space n} (hz : z ∈ e.target) (hz' : e.symm z ∈ e'.source) :
    AnalyticAt ℂ (e' ∘ e.symm) z :=
  he'.coordinates (e.symm.continuousAt hz) hz' (he.analytic_lift hj hz)

/-- Use the entire family of adapted charts in the atlas. Only
`chartAt` uses the particular choice of a chart through each point. -/
@[expose, instance_reducible] def charts (j : M → Point d) (c : M → OpenPartialHomeomorph M (Space n))
    (hc : ∀ x, x ∈ (c x).source) (ha : ∀ x, Adapted j (c x)) : ChartedSpace (Space n) M where
  atlas := {e | Adapted j e}
  chartAt := c
  mem_chart_source := hc
  chart_mem_atlas := ha

theorem manifold (hj : Continuous j) {c : M → OpenPartialHomeomorph M (Space n)}
    (hc : ∀ x, x ∈ (c x).source) (ha : ∀ x, Adapted j (c x)) :
    letI := charts j c hc ha
    IsManifold 𝓘(ℂ, Space n) ω M := by
  let _ := charts j c hc ha
  apply isManifold_of_contDiffOn
  intro e e' he he' z hz
  exact ((show Adapted j e from he).transition he' hj hz.1.1 hz.1.2).contDiffAt.contDiffWithinAt

end UniformSkoda.MongeAmpere
