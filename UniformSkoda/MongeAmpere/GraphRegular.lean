module

public import UniformSkoda.Paper.GeneratorRatio
public import UniformSkoda.WeightedGraphUnique

/-!
# Holomorphicity of the graph density in formula (2)

Recover the graph parametrization from the analytic inverse of the
base and independent coordinates. This uses only continuity of the
graph and the nonzero partial already in its defining data.
-/

public section
noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace UniformSkoda.GraphChart

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {n : ℕ} {s : ℂ}
  (D : GraphChart M S t n s)

theorem analyticAt_graph {z : LogSpace D.p D.q} (hz : z ∈ D.U) :
    AnalyticAt ℂ D.σ z := by
  have ha : AnalyticAt ℂ ((fun y : S => t y) ∘ D.f) (D.σ z) :=
    (D.analytic.contDiffAt (D.isOpen_V.mem_nhds (D.maps hz))).analyticAt
  obtain ⟨e, hw, he, hinv⟩ := base_coordinates_inverse ha (D.partial_ne z hz)
  have heq (y) (hy : y ∈ D.U) : e (D.σ y) = (s, y) := by
    rw [he]
    exact Prod.ext (D.base y hy) (D.proj y hy)
  have hσ := D.diff.continuousOn.continuousAt (D.isOpen_U.mem_nhds hz)
  have h : AnalyticAt ℂ (fun y : LogSpace D.p D.q => (s, y)) z :=
    analyticAt_const.prod analyticAt_id
  refine (hinv.comp_of_eq h (heq z hz).symm).congr ?_
  filter_upwards [D.isOpen_U.eventually_mem hz, hσ.eventually (e.open_source.eventually_mem hw)]
    with y hy hy'
  exact (congrArg e.symm (heq y hy).symm).trans (e.left_inv hy')

theorem analyticAt_basePartial {w} (hw : w ∈ D.V) :
    AnalyticAt ℂ (basePartial (fun y : S => t y) D.f) w := by
  let F := (fun y : S => t y) ∘ D.f
  have ha (u) (hu : u ∈ D.V) : AnalyticAt ℂ F u :=
    (D.analytic.contDiffAt (D.isOpen_V.mem_nhds hu)).analyticAt
  let L := ContinuousLinearMap.apply ℂ ℂ ((Pi.single none 1, 0) : Ambient D.p D.q)
  refine ((L.analyticAt _).comp (ha w hw).fderiv).congr ?_
  filter_upwards [D.isOpen_V.eventually_mem hw] with u hu
  exact (basePartial_eq_fderiv (t := fun y : S => t y) (f := D.f)
    (ha u hu).differentiableAt).symm

theorem analyticAt_relative (Ω : CanonicalForm M S t (n + 1)) {z} (hz : z ∈ D.U) :
    AnalyticAt ℂ (D.relative Ω) z := by
  have ha := Ω.analyticAt_coefficient D.dim_succ D.isOpen_V D.param D.analytic (D.maps hz)
  exact (ha.div (D.analyticAt_basePartial (D.maps hz)) (D.partial_ne z hz)).comp
    (D.analyticAt_graph hz)

end UniformSkoda.GraphChart
