module

public import UniformSkoda.Integration.Local
public import UniformSkoda.Integration.MetricTrace
public import UniformSkoda.Integration.ChartPsh
import UniformSkoda.Kahler.LeviMatrix

/-!
# Local potentials for a fixed Kähler metric

The background forms in Theorem 2.9 only use continuous local corrections.
To recover Li's additional integration-by-parts argument we assume here
that these corrections really are smooth local potentials for the given
ambient metric. We derive the identity on each smooth fibre by holomorphic
pullback and a polarization in the graph coordinates.
-/

public section
noncomputable section

open Set Filter Matrix Metric UniformSkoda.TestFunction
open scoped Topology ContDiff ComplexOrder

namespace UniformSkoda.Integration

variable {n : ℕ} {φ : (Fin n → ℂ) → ℝ} {x : Fin n → ℂ}

/-- The line test identifies every entry of the complex Hessian. -/
theorem gram_of_levi {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hφ : ContDiffAt ℝ 2 φ x) (h : ∀ v, levi φ x v = 4 * matrixLength H v) :
    ∀ i j, H j i = dd i j (fun y => (φ y : ℂ)) x / 4 :=
  fun i j => congrArg (fun B => B j i) (UniformSkoda.Kahler.hessian_unique hH hφ h)

end UniformSkoda.Integration

namespace UniformSkoda.Snc.Family

open UniformSkoda.Integration

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}

/-- The local potentials represent the metric, tested on every
ambient complex line in every framed polydisc. -/
@[expose] def AmbientMetric.HasPotentials (G : S.AmbientMetric) : Prop :=
  ∀ (P : S.Polydisc) (V : Frame X), V ∈ S.frames → MapsTo P.map (closedBall 0 1) V.domain →
    ContDiffOn ℝ ∞ (V.pot ∘ P.map) (ball 0 1) ∧
    ∀ z ∈ ball 0 1, ∀ v, levi (V.pot ∘ P.map) z v = 4 * G.lengthSq P z v

variable {G : S.AmbientMetric} {V : Frame X} {t : ℂ}

theorem AmbientMetric.HasPotentials.graph (hg : G.HasPotentials) (P : S.Polydisc)
    (hV : V ∈ S.frames) (hm : MapsTo P.map (closedBall 0 1) V.domain) (t : ℂ) :
    PotentialOn (G.graphGram P t) (V.pot ∘ P.graphParam t) (P.graphDomain t) := by
  obtain ⟨hs, he⟩ := hg P V hV hm
  constructor
  · intro z hz
    exact ((hs.contDiffAt (isOpen_ball.mem_nhds (P.graph_mem hz))).comp z
      ((P.analyticAt_graph hz).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
  · exact fun _ hz => G.graphGram_posDef P hz
  intro z hz
  have hφ : ContDiffAt ℝ 2 (V.pot ∘ P.map) (P.graph t z) :=
    (hs.contDiffAt (isOpen_ball.mem_nhds (P.graph_mem hz))).of_le (by simp)
  have hgr : ContDiffAt ℂ 2 (P.graph t) z := (P.analyticAt_graph hz).contDiffAt
  exact gram_of_levi (G.graphGram_posDef P hz).isHermitian
    (hφ.comp z (hgr.restrict_scalars ℝ)) fun v => by
      change levi ((V.pot ∘ P.map) ∘ P.graph t) z v = _
      rw [levi_comp hφ hgr, G.matrixLength_graphGram, he _ (P.graph_mem hz)]

/-- The subdomains on which the varying adjugate can be tested in
a fixed finite family of line directions. -/
@[expose] def AmbientMetric.TestDomain (G : S.AmbientMetric) (t : ℂ)
    (P : S.Polydisc) (V : Frame X) (U : Set (Fin n → ℂ)) : Prop :=
  V ∈ S.frames ∧ MapsTo P.map (closedBall 0 1) V.domain ∧
    ConeOn (G.graphGram P t) (P.graphDomain t) U

end UniformSkoda.Snc.Family
