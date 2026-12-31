module

public import UniformSkoda.TestFunction.VolumeGraph
public import UniformSkoda.TestFunction.Transition

/-!
# Differential of the independent fibre transition

The ambient change of adapted charts intertwines the graph maps as
germs on a nonzero fibre. Differentiating this identity gives the
change of tangent vectors needed for the Hermitian density.
-/

public section
noncomputable section

open Set Metric Filter
open scoped Topology

namespace UniformSkoda.Snc.Family.Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (P R : S.Polydisc)

/-- Change of the independent coordinates on an overlap. -/
@[expose] def graphTransition (t : ℂ) : (Fin (d - 1) → ℂ) → (Fin (d - 1) → ℂ) :=
  R.graphProjection ∘ (R.map.symm ∘ P.map) ∘ P.graph t

variable {t : ℂ} {z w : Fin (d - 1) → ℂ} (hz : z ∈ P.graphDomain t)
    (hw : w ∈ R.graphDomain t) (he : R.graphParam t w = P.graphParam t z)

include hz hw he

theorem graphTransition_eq : P.graphTransition R t z = w := by
  have h := P.transition_eq R (P.graph_mem hz) (R.graph_mem hw) he
  exact (congrArg R.graphProjection h).trans (R.graphProjection_graph t w)

theorem analyticAt_graphTransition : AnalyticAt ℂ (P.graphTransition R t) z :=
  (R.graphProjection.analyticAt _).comp
    ((analyticAt_transition (P.graph_mem hz) (R.graph_mem hw) he.symm).comp
      (P.analyticAt_graph hz))

theorem graphTransition_germ (ht : t ≠ 0) :
    R.graph t ∘ P.graphTransition R t =ᶠ[𝓝 z] (R.map.symm ∘ P.map) ∘ P.graph t := by
  have h₁ := transition_inverse (P.graph_mem hz) (R.graph_mem hw) he.symm
  have h₂ := (transition_tendsto (P.graph_mem hz) (R.graph_mem hw) he.symm).eventually
    (isOpen_ball.eventually_mem (R.graph_mem hw))
  have hc := (P.analyticAt_graph hz).continuousAt
  filter_upwards [(P.isOpen_graphDomain t).eventually_mem hz,
    hc.eventually h₁, hc.eventually h₂] with x hx hi hb
  apply (R.graph_recover ht hb _).2
  simp only [Function.comp_apply, hi]
  exact P.graphParam_mem hx

/-- The diagram of graph differentials and the ambient differential commutes. -/
theorem graphTransition_fderiv (ht : t ≠ 0) (v : Fin (d - 1) → ℂ) :
    fderiv ℂ (R.graph t) w (fderiv ℂ (P.graphTransition R t) z v) =
      fderiv ℂ (R.map.symm ∘ P.map) (P.graph t z) (fderiv ℂ (P.graph t) z v) := by
  have hf := (P.graphTransition_germ R hz hw he ht).fderiv_eq (𝕜 := ℂ)
  have hr : DifferentiableAt ℂ (R.graph t) (P.graphTransition R t z) := by
    rw [P.graphTransition_eq R hz hw he]
    exact (R.analyticAt_graph hw).differentiableAt
  rw [fderiv_comp z hr (P.analyticAt_graphTransition R hz hw he).differentiableAt,
    P.graphTransition_eq R hz hw he, fderiv_comp z
    (analyticAt_transition (P.graph_mem hz) (R.graph_mem hw) he.symm).differentiableAt
    (P.analyticAt_graph hz).differentiableAt] at hf
  exact congrArg (fun L => L v) hf

end UniformSkoda.Snc.Family.Polydisc
