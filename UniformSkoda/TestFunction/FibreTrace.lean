module

public import UniformSkoda.TestFunction.Background
public import UniformSkoda.TestFunction.FrameTrace
public import UniformSkoda.TestFunction.Transition

/-!
# Intrinsic trace on a smooth fibre

A local calculation of the trace uses both an adapted chart and a unitary
frame for the tangent hyperplane. Neither choice affects the answer. In
particular a different chart may have a different number of factors.
-/

public section
noncomputable section

open Set Metric UniformSkoda.TestFunction

namespace UniformSkoda.Snc.Family.AmbientMetric

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}

/-- A point in an adapted chart with an orthonormal basis of the tangent
hyperplane to its fibre. -/
structure UnitFrame (G : S.AmbientMetric) (x : X) where
  chart : S.Polydisc
  z : Ambient chart.p chart.q
  inside : z ∈ ball 0 1
  atPoint : chart.map z = x
  vectors : Fin n → Ambient chart.p chart.q
  unitary : IsFrame (G.lengthSq chart z) (tangent chart.a z) vectors

variable {G : S.AmbientMetric} {x : X}

namespace UnitFrame

/-- Compute the trace in one representative. -/
@[expose] def trace (F : G.UnitFrame x) (f : X → ℝ) : ℝ :=
  leviTrace (f ∘ F.chart.map) F.z F.vectors

/-- The pushed frame and the chosen frame at the target give the same
trace by real polarization. -/
theorem trace_eq (F H : G.UnitFrame x) (f : X → ℝ)
    (hf : ContDiffAt ℝ 2 (f ∘ H.chart.map) H.z) :
    F.trace f = H.trace f := by
  have he := H.atPoint.trans F.atPoint.symm
  have hm := G.change F.chart H.chart F.inside H.inside he
  have hu := F.chart.transition_frame H.chart F.inside H.inside he hm F.unitary
  exact (F.chart.transition_leviTrace H.chart F.inside H.inside he f hf F.vectors).trans
    (hu.leviTrace_eq H.unitary _ _)

end UnitFrame

open Classical in
/-- The real trace of the Levi form restricted to a fibre. It is set to
zero where no unit frame exists. All applications below establish
existence at every point of all sufficiently small punctured fibres. -/
@[expose] def fibreTrace (G : S.AmbientMetric) (f : X → ℝ) (x : X) : ℝ :=
  if h : Nonempty (G.UnitFrame x) then (Classical.choice h).trace f else 0

theorem fibreTrace_eq (F : G.UnitFrame x) (f : X → ℝ)
    (hf : ContDiffAt ℝ 2 (f ∘ F.chart.map) F.z) :
    G.fibreTrace f x = leviTrace (f ∘ F.chart.map) F.z F.vectors := by
  rw [fibreTrace, dite_eq_left (show Nonempty (G.UnitFrame x) from ⟨F⟩)]
  exact UnitFrame.trace_eq _ F f hf

theorem frame_on_chart (G : S.AmbientMetric) (P : S.Polydisc)
    {z : Ambient P.p P.q} (hz : z ∈ ball 0 1) (ht : S.π (P.map z) ≠ 0) :
    ∃ e : Fin n → Ambient P.p P.q, IsFrame (G.lengthSq P z) (tangent P.a z) e := by
  have hπ : productMap P.a z ≠ 0 := by
    rwa [productMap, ← P.equation z (ball_subset_closedBall hz)]
  apply (G.hermitian P (ball_subset_closedBall hz)).exists_frame
  rw [finrank_tangent hπ]
  exact Nat.add_right_cancel P.dim

/-- Compute in any local chart on a punctured fibre. -/
theorem fibreTrace_eq_on (G : S.AmbientMetric) (f : X → ℝ) (P : S.Polydisc)
    {z : Ambient P.p P.q} (hz : z ∈ ball 0 1)
    {e : Fin n → Ambient P.p P.q} (he : IsFrame (G.lengthSq P z) (tangent P.a z) e)
    (hf : ContDiffAt ℝ 2 (f ∘ P.map) z) :
    G.fibreTrace f (P.map z) = leviTrace (f ∘ P.map) z e :=
  fibreTrace_eq (G := G) ⟨P, z, hz, rfl, e, he⟩ f hf

/-- Every frame of the same point can be used to evaluate the trace. -/
theorem trace_in_all_charts (G : S.AmbientMetric) (f : X → ℝ)
    (F : G.UnitFrame x) (hf : ContDiffAt ℝ 2 (f ∘ F.chart.map) F.z)
    (P : S.Polydisc) {z : Ambient P.p P.q} (hz : z ∈ ball 0 1) (hx : P.map z = x)
    {e : Fin n → Ambient P.p P.q} (he : IsFrame (G.lengthSq P z) (tangent P.a z) e) :
    ContDiffAt ℝ 2 (f ∘ P.map) z ∧ leviTrace (f ∘ P.map) z e = G.fibreTrace f x := by
  have hs := P.transition_smooth F.chart hz F.inside (F.atPoint.trans hx.symm) f hf
  exact ⟨hs, (G.fibreTrace_eq_on f P hz he hs).symm.trans (congrArg _ hx)⟩

end UniformSkoda.Snc.Family.AmbientMetric
