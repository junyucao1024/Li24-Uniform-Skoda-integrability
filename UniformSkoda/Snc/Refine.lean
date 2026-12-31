module

public import UniformSkoda.Snc.RefineCharts
public import UniformSkoda.Integration.Kahler
public import UniformSkoda.TestFunction.Volume

/-!
# Metrics and fibre volume under connected refinement

The same Hermitian matrices are used in corresponding polydiscs.
Their ambient transition maps, restrictions to the graph, volume
densities and local Kähler potentials are unchanged. Hence the actual
family of glued measures agrees for every parameter.
-/

public section
noncomputable section

open Set Metric MeasureTheory

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : ℕ}

section MetricTransport

variable [TopologicalSpace X] [ChartedSpace E X] {S : Family E X I d}

namespace AmbientMetric

variable (G : S.AmbientMetric) (H : S.refine.AmbientMetric)

/-- Transport the metric to the same charts with split labels. -/
@[expose] def «refine» : S.refine.AmbientMetric where
  gram Q := G.gram Q.forget
  continuous Q := G.continuous Q.forget
  positive Q := G.positive Q.forget
  overlap Q R := G.overlap Q.forget R.forget

/-- Use the matrix of the unique lift of each old chart. -/
@[expose] def forget : S.AmbientMetric where
  gram P := H.gram P.refine
  continuous P := H.continuous P.refine
  positive P := H.positive P.refine
  overlap P R := H.overlap P.refine R.refine

@[simp] theorem refine_gram (P : S.Polydisc) : G.refine.gram P.refine = G.gram P := rfl

@[simp] theorem refine_lengthSq (P : S.Polydisc) :
    G.refine.lengthSq P.refine = G.lengthSq P := rfl

@[simp] theorem refine_forget : G.refine.forget = G := rfl

private theorem gram_heq {P R : S.Polydisc} (he : P = R) : HEq (G.gram P) (G.gram R) := by
  subst R
  rfl

@[simp] theorem forget_refine : H.forget.refine = H := by
  have hg : H.forget.refine.gram = H.gram :=
    funext fun Q => eq_of_heq (H.gram_heq Q.forget_refine)
  unfold AmbientMetric.refine
  congr 1

end AmbientMetric

/-- An ambient metric can be specified in either labelling. -/
@[expose] def refineMetricEquiv (S : Family E X I d) :
    S.AmbientMetric ≃ S.refine.AmbientMetric where
  toFun := AmbientMetric.refine
  invFun := AmbientMetric.forget
  left_inv := AmbientMetric.refine_forget
  right_inv := AmbientMetric.forget_refine

end MetricTransport

variable [MetricSpace X] [ChartedSpace E X] {S : Family E X I d}

namespace Polydisc

variable (P : S.Polydisc) (Q : S.refine.Polydisc)

@[simp] theorem refine_framed : P.refine.Framed ↔ P.Framed := Iff.rfl

@[simp] theorem forget_framed : Q.forget.Framed ↔ Q.Framed := Iff.rfl

@[simp] theorem refine_small : P.refine.small = P.small := rfl

@[simp] theorem forget_small : Q.forget.small = Q.small := rfl

@[simp] theorem refine_graphParam (t : ℂ) : P.refine.graphParam t = P.graphParam t := rfl

@[simp] theorem forget_graphParam (t : ℂ) : Q.forget.graphParam t = Q.graphParam t := rfl

@[simp] theorem refine_graphDomain (t : ℂ) : P.refine.graphDomain t = P.graphDomain t := rfl

@[simp] theorem forget_graphDomain (t : ℂ) : Q.forget.graphDomain t = Q.graphDomain t := rfl

end Polydisc

namespace AmbientMetric

section Potentials

variable {n : ℕ} {T : Family E X I (n + 1)} {G : T.AmbientMetric}

theorem HasPotentials.refine (hG : G.HasPotentials) : G.refine.HasPotentials :=
  fun Q => hG Q.forget

theorem HasPotentials.forget {H : T.refine.AmbientMetric} (hH : H.HasPotentials) :
    H.forget.HasPotentials :=
  fun P => hH P.refine

@[simp] theorem refine_hasPotentials : G.refine.HasPotentials ↔ G.HasPotentials :=
  ⟨fun h => h.forget, fun h => h.refine⟩

end Potentials

variable (G : S.AmbientMetric)

@[simp] theorem refine_graphGram (P : S.Polydisc) (t : ℂ) :
    G.refine.graphGram P.refine t = G.graphGram P t := rfl

@[simp] theorem refine_graphDensity (P : S.Polydisc) (t : ℂ) :
    G.refine.graphDensity P.refine t = G.graphDensity P t := rfl

@[simp] theorem refine_volumeChart (P : S.Polydisc) (t : ℂ) :
    G.refine.volumeChart P.refine t = G.volumeChart P t := rfl

@[simp] theorem refine_volumeCharts (t : ℂ) :
    G.refine.volumeCharts t = G.volumeCharts t := by
  ext c
  constructor
  · rintro ⟨Q, rfl⟩
    exact ⟨Q.forget, rfl⟩
  · rintro ⟨P, rfl⟩
    exact ⟨P.refine, rfl⟩

/-- Equality of measures including the convention at parameters where
the compactness and coverage conditions are absent. -/
@[simp] theorem refine_volume [MeasurableSpace X] [BorelSpace X] :
    G.refine.volume = G.volume := by
  classical
  funext t
  let V (A : Set (VolumeChart X (d - 1))) : Measure X :=
    if h : t ≠ 0 ∧ IsCompact (S.fibre t) ∧ VolumeChart.Atlas (S.fibre t) A then
      (h.2.2.existsUnique_volume h.2.1).choose
    else 0
  exact congrArg V (G.refine_volumeCharts t)

end AmbientMetric

variable [MeasurableSpace X] (S) (μ : ℂ → Measure X)

@[simp] theorem refine_regularVolume : S.refine.RegularVolume μ ↔ S.RegularVolume μ :=
  ⟨fun h P => h P.refine, fun h Q => h Q.forget⟩

@[simp] theorem refine_hermitianVolume : S.refine.HermitianVolume μ ↔ S.HermitianVolume μ :=
  ⟨fun h P => h P.refine, fun h Q => h Q.forget⟩

@[simp] theorem refine_positiveRegularVolume :
    S.refine.PositiveRegularVolume μ ↔ S.PositiveRegularVolume μ :=
  ⟨fun h P => h P.refine, fun h Q => h Q.forget⟩

@[simp] theorem refine_positiveHermitianVolume :
    S.refine.PositiveHermitianVolume μ ↔ S.PositiveHermitianVolume μ :=
  ⟨fun h P => h P.refine, fun h Q => h Q.forget⟩

end UniformSkoda.Snc.Family
