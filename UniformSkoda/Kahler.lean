module

public import UniformSkoda.Kahler.Coordinates
public import UniformSkoda.Integration.Kahler
public import UniformSkoda.TestFunction.Transition

/-!
# Construction of the ambient metric from Kähler potentials

Compute each coefficient matrix in one potential domain through the
point. Pluriharmonic differences give the same matrix in any other
domain, so the choices are continuous and transform as a tensor.
This recovers the background used by §§2.1–2.3 from local potentials.
-/

public section
noncomputable section

open Matrix Set Metric Filter UniformSkoda.TestFunction UniformSkoda.Kahler
open scoped Topology ContDiff ComplexOrder

namespace UniformSkoda.Snc.Family.KahlerPotentials

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ}
    {S : Family E X I d} (h : S.KahlerPotentials)

/-- Choose a potential through each point only for defining the matrix.
The equality below allows any local choice. -/
@[expose] def matrix (P : S.Polydisc) (z : Ambient P.p P.q) :
    Matrix (Option (Fin P.p) ⊕ Fin P.q) (Option (Fin P.p) ⊕ Fin P.q) ℂ :=
  gram ((h.cover (P.map z)).choose.pot ∘ P.map) z

variable (P : S.Polydisc) {z : Ambient P.p P.q} {V : Frame X}

theorem matrix_eq (hz : z ∈ closedBall 0 1) (hv : V ∈ S.frames) (hm : P.map z ∈ V.domain) :
    h.matrix P z = gram (V.pot ∘ P.map) z := by
  obtain ⟨hw, hx⟩ := (h.cover (P.map z)).choose_spec
  exact gram_ext ((h.smooth P _ hw z hz hx).of_le (by simp))
    ((h.smooth P V hv z hz hm).of_le (by simp)) (h.agree P _ V hw hv z hz hx hm)

theorem length_eq (hz : z ∈ closedBall 0 1) (hv : V ∈ S.frames)
    (hm : P.map z ∈ V.domain) (v : Ambient P.p P.q) :
    levi (V.pot ∘ P.map) z v = 4 * matrixLength (h.matrix P z) (coords v) := by
  rw [h.matrix_eq P hz hv hm]
  exact gram_length ((h.smooth P V hv z hz hm).of_le (by simp)) _

theorem posDef (hz : z ∈ closedBall 0 1) : (h.matrix P z).PosDef := by
  obtain ⟨V, hv, hm⟩ := h.cover (P.map z)
  rw [h.matrix_eq P hz hv hm]
  exact gram_positive ((h.smooth P V hv z hz hm).of_le (by simp)) (h.positive P V hv z hz hm)

theorem continuousOn : ContinuousOn (h.matrix P) (closedBall 0 1) := by
  intro z hz
  obtain ⟨V, hv, hm⟩ := h.cover (P.map z)
  have hc : ContinuousAt (gram (V.pot ∘ P.map)) z :=
    gram_continuousAt ((h.smooth P V hv z hz hm).of_le (by simp))
  have hm' := (P.map.continuousAt (P.source hz)).eventually (V.isOpen.eventually_mem hm)
  change Tendsto (h.matrix P) _ _
  rw [h.matrix_eq P hz hv hm]
  refine hc.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hm'.filter_mono nhdsWithin_le_nhds] with y hy hy'
  exact (h.matrix_eq P hy hv hy').symm

theorem change (R : S.Polydisc) {w : Ambient R.p R.q}
    (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1) (he : R.map w = P.map z)
    (v : Ambient P.p P.q) :
    matrixLength (h.matrix R w) (coords (fderiv ℂ (R.map.symm ∘ P.map) z v)) =
      matrixLength (h.matrix P z) (coords v) := by
  obtain ⟨V, hv, hm⟩ := h.cover (P.map z)
  have hr : R.map w ∈ V.domain := he.symm ▸ hm
  have hf : ContDiffAt ℝ 2 (V.pot ∘ R.map) ((R.map.symm ∘ P.map) z) := by
    rw [P.transition_eq R hz hw he]
    exact (h.smooth R V hv w (ball_subset_closedBall hw) hr).of_le (by simp)
  apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
  rw [← h.length_eq R (ball_subset_closedBall hw) hv hr,
    ← h.length_eq P (ball_subset_closedBall hz) hv hm,
    levi_congr (P.transition_comp R hz hw he V.pot),
    levi_comp hf (P.transition_contDiffAt R hz hw he), P.transition_eq R hz hw he]

/-- The Hermitian metric with these local potentials, including at
intersection points of any number of central components. -/
@[expose] def metric : S.AmbientMetric where
  gram := h.matrix
  continuous := h.continuousOn
  positive P _ hz := h.posDef P hz
  overlap P R _ _ hz hw he := pairing_change
    (h.posDef P (ball_subset_closedBall hz)).isHermitian
    (h.posDef R (ball_subset_closedBall hw)).isHermitian
    _ (h.change P R hz hw he)

end UniformSkoda.Snc.Family.KahlerPotentials

namespace UniformSkoda.Snc.Family.KahlerPotentials

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ}
    {S : Family E X I (n + 1)} (h : S.KahlerPotentials)

/-- The constructed metric satisfies the potential identity needed
for the fibrewise integration by parts argument. -/
theorem hasPotentials : h.metric.HasPotentials := by
  intro P V hv hm
  exact ⟨fun z hz => (h.smooth P V hv z (ball_subset_closedBall hz)
    (hm (ball_subset_closedBall hz))).contDiffWithinAt, fun z hz =>
      h.length_eq P (ball_subset_closedBall hz) hv (hm (ball_subset_closedBall hz))⟩

end UniformSkoda.Snc.Family.KahlerPotentials
