module

public import UniformSkoda.TestFunction.Background

/-!
# A Kähler metric specified by its local potentials

On a semistable family one may specify the Kähler form by smooth
strictly plurisubharmonic potentials with pluriharmonic differences.
Express these properties in the adapted charts, including along the
coordinate hyperplanes. No metric coefficients or estimates are inputs.
-/

public section

open Set Metric UniformSkoda.TestFunction
open scoped ContDiff

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ}

/-- Smooth strictly plurisubharmonic local potentials with equal Levi
forms on overlaps, tested on the charts used around the central fibre. -/
structure KahlerPotentials (S : Family E X I d) : Prop where
  /-- The potential domains cover the total space. -/
  cover : ∀ x, ∃ V ∈ S.frames, x ∈ V.domain
  /-- Smoothness in adapted coordinates. -/
  smooth : ∀ (P : S.Polydisc) (V : Frame X), V ∈ S.frames →
    ∀ z ∈ closedBall 0 1, P.map z ∈ V.domain → ContDiffAt ℝ ∞ (V.pot ∘ P.map) z
  /-- Strict positivity of the Levi form on nonzero tangent vectors. -/
  positive : ∀ (P : S.Polydisc) (V : Frame X), V ∈ S.frames →
    ∀ z ∈ closedBall 0 1, P.map z ∈ V.domain →
    ∀ v, v ≠ 0 → 0 < levi (V.pot ∘ P.map) z v
  /-- The difference of any two local potentials has zero Levi form. -/
  agree : ∀ (P : S.Polydisc) (V W : Frame X), V ∈ S.frames → W ∈ S.frames →
    ∀ z ∈ closedBall 0 1, P.map z ∈ V.domain → P.map z ∈ W.domain →
    ∀ v, levi (V.pot ∘ P.map) z v = levi (W.pot ∘ P.map) z v

end UniformSkoda.Snc.Family
