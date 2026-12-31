module

public import UniformSkoda.Integration.Kahler
public import UniformSkoda.TestFunction.Estimate

/-!
# Smooth tests and localization of the fibre trace

Smoothness in ambient charts is only required at points of the chosen
fibre. The specific profile used in Lemma 2.1 is smooth even at the
cutoff, so it is an admissible distributional test.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace UniformSkoda.TestFunction.Profile

theorem smooth_speed (n : ℕ) (C D b T : ℝ) : ContDiff ℝ ∞ (speed n C D b T) := by
  unfold speed phase
  fun_prop

theorem smooth_phi (n : ℕ) (C D b T : ℝ) : ContDiff ℝ ∞ (phi n C D b T) := by
  refine contDiff_infty_iff_deriv.mpr ⟨differentiable_phi n C D b T, ?_⟩
  rw [deriv_phi]
  exact (smooth_speed n C D b T).neg

end UniformSkoda.TestFunction.Profile

namespace UniformSkoda.TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m n : ℕ}

@[simp] theorem leviTrace_zero (x : E) (e : Fin n → E) :
    leviTrace (fun _ => 0) x e = 0 := by simp [leviTrace, levi, second]

theorem leviTrace_sum (f : Fin m → E → ℝ) {x : E} (e : Fin n → E)
    (hf : ∀ j, ContDiffAt ℝ 2 (f j) x) (s : Finset (Fin m)) :
    leviTrace (fun y => ∑ j ∈ s, f j y) x e = ∑ j ∈ s, leviTrace (f j) x e := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ContDiffAt ℝ 2 (fun y => ∑ j ∈ s, f j y) x :=
      ContDiffAt.sum (fun j _ => hf j)
    simp only [Finset.sum_insert ha]
    exact (leviTrace_add (hf a) hs e).trans (congrArg (_ + ·) ih)

end UniformSkoda.TestFunction

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n m : ℕ} {S : Family E X I (n + 1)}
    {i : I} {t : ℂ} {h f g : X → ℝ} {x : X}

/-- Smoothness tested at every point of this fibre in adapted charts. -/
@[expose] def SmoothAlong (S : Family E X I (n + 1)) (t : ℂ) (f : X → ℝ) : Prop :=
  ∀ (P : S.Polydisc) ⦃z⦄, z ∈ ball 0 1 → P.map z ∈ S.fibre t →
    ContDiffAt ℝ ∞ (f ∘ P.map) z

theorem SmoothAlong.mul (hf : S.SmoothAlong t f) (hg : S.SmoothAlong t g) :
    S.SmoothAlong t (f * g) :=
  fun P _ hz hx => (hf P hz hx).mul (hg P hz hx)

theorem SmoothAlong.graph (hf : S.SmoothAlong t f) (P : S.Polydisc) :
    ContDiffOn ℝ ∞ (f ∘ P.graphParam t) (P.graphDomain t) := by
  intro z hz
  exact ((hf P (P.graph_mem hz) (P.graphParam_mem hz)).comp z
    ((P.analyticAt_graph hz).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt

theorem DivisorFunction.test_smoothAlong (hh : S.DivisorFunction i h) (ht : t ≠ 0)
    (C D δ : ℝ) : S.SmoothAlong t (testPotential n C D δ h t) := by
  intro P z hz hx
  have hlog := ((hh.smooth P).contDiffAt (isOpen_ball.mem_nhds hz)).log
    (hh.positive_on_fibre ht hx).ne'
  exact (Profile.smooth_phi n C D (Real.log δ) (logLength t)).contDiffAt.comp z hlog

namespace AmbientMetric

variable (G : S.AmbientMetric)

theorem fibreTrace_zero_of_local (he : f =ᶠ[𝓝 x] 0) : G.fibreTrace f x = 0 := by
  classical
  rw [fibreTrace]
  split
  · next h =>
    let F : G.UnitFrame x := Classical.choice h
    have ht : Tendsto F.chart.map (𝓝 F.z) (𝓝 x) := by
      exact (F.chart.map.continuousAt (F.chart.source
        (ball_subset_closedBall F.inside))).tendsto.mono_right (congrArg nhds F.atPoint).le
    have hzero : f ∘ F.chart.map =ᶠ[𝓝 F.z] fun _ => 0 := he.comp_tendsto ht
    exact (leviTrace_congr hzero F.vectors).trans (leviTrace_zero _ _)
  · rfl

/-- Add the local traces across an ambient partition of unity at this
point. The smooth terms may have overlapping support. -/
theorem fibreTrace_sum {w : Fin m → X → ℝ} (hx : x ∈ S.fibre t)
    (hw : ∀ j, S.SmoothAlong t (w j))
    (he : ∀ᶠ y in 𝓝 x, f y = ∑ j, w j y) :
    G.fibreTrace f x = ∑ j, G.fibreTrace (w j) x := by
  classical
  by_cases h : Nonempty (G.UnitFrame x)
  · let F : G.UnitFrame x := Classical.choice h
    have ht : Tendsto F.chart.map (𝓝 F.z) (𝓝 x) := by
      exact (F.chart.map.continuousAt (F.chart.source
        (ball_subset_closedBall F.inside))).tendsto.mono_right (congrArg nhds F.atPoint).le
    have hsum : f ∘ F.chart.map =ᶠ[𝓝 F.z] fun z => ∑ j, (w j ∘ F.chart.map) z :=
      ht.eventually he
    have hd (j) : ContDiffAt ℝ 2 (w j ∘ F.chart.map) F.z :=
      (hw j F.chart F.inside (by rwa [F.atPoint])).of_le (by simp)
    rw [fibreTrace, dite_eq_left h]
    exact (leviTrace_congr hsum F.vectors).trans
      ((leviTrace_sum (fun j => w j ∘ F.chart.map) _ hd Finset.univ).trans
        (Finset.sum_congr rfl fun j _ => (fibreTrace_eq F (w j) (hd j)).symm))
  · simp [fibreTrace, h]

end AmbientMetric
end UniformSkoda.Snc.Family
