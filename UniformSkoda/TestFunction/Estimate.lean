module

public import UniformSkoda.TestFunction.Uniform

/-!
# The composed potential on the fibres

The scalar calculation is applied with the actual squared gradient
and Levi trace of the logarithmic height. The same function is used in
all charts. The profile is flat at the upper cutoff.
-/

public section
noncomputable section

open Set Filter Metric Real UniformSkoda.TestFunction UniformSkoda.TestFunction.Profile
open scoped Topology

namespace UniformSkoda.Snc.Family

/-- Li's `v = Φ(log h)` with constants chosen independently of the parameter. -/
@[expose] def testPotential {X : Type*} (n : ℕ) (C D δ : ℝ) (h : X → ℝ)
    (t : ℂ) (x : X) : ℝ := Profile.test n C D δ ‖t‖ (h x)

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {G : S.AmbientMetric} {h : X → ℝ} {i : I} {t : ℂ} {x : X}
    {B C D δ : ℝ}

namespace DivisorFunction

theorem smooth_log_at (hh : S.DivisorFunction i h) (ht : t ≠ 0)
    (P : S.Polydisc) {z : Ambient P.p P.q} (hz : z ∈ ball 0 1) (hx : P.map z ∈ S.fibre t) :
    ContDiffAt ℝ 2 ((Real.log ∘ h) ∘ P.map) z := by
  have hd : ContDiffAt ℝ 2 (h ∘ P.map) z :=
    ((hh.smooth P).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp)
  exact hd.log (hh.positive_on_fibre ht hx).ne'

theorem smooth_test (hh : S.DivisorFunction i h) (ht : t ≠ 0)
    (P : S.Polydisc) {z : Ambient P.p P.q} (hz : z ∈ ball 0 1) (hx : P.map z ∈ S.fibre t)
    (C D δ : ℝ) : ContDiffAt ℝ 2 (testPotential n C D δ h t ∘ P.map) z :=
  (contDiff_phi n C D (log δ) (logLength t)).contDiffAt.comp z (hh.smooth_log_at ht P hz hx)

/-- The chain rule for Li's test function in any unit frame. -/
theorem test_trace (hh : S.DivisorFunction i h) (ht : t ≠ 0) (hx : x ∈ S.fibre t)
    (F : G.UnitFrame x) (C D δ : ℝ) :
    G.fibreTrace (testPotential n C D δ h t) x =
      traceValue n C D (log δ) (logLength t) (log (h x))
        (frameEnergy ((Real.log ∘ h) ∘ F.chart.map) F.z F.vectors) (F.trace (Real.log ∘ h)) := by
  have hz : F.chart.map F.z ∈ S.fibre t := F.atPoint.symm ▸ hx
  have hd := hh.smooth_log_at ht F.chart F.inside hz
  rw [AmbientMetric.fibreTrace_eq F _ (hh.smooth_test ht F.chart F.inside hz C D δ)]
  have he : ((Real.log ∘ h) ∘ F.chart.map) F.z = log (h x) := by simp [F.atPoint]
  exact (leviTrace_phi hd F.vectors C D (log δ) (logLength t)).trans (by rw [he]; rfl)

/-- If a chart lies outside the support the trace vanishes, even on
the cutoff level itself. -/
theorem trace_zero (hh : S.DivisorFunction i h) (hn : 0 < n) (ht : t ≠ 0)
    (hx : x ∈ S.fibre t) (F : G.UnitFrame x) (hδ : 0 < δ) (hhx : δ ≤ h x) (C D : ℝ) :
    G.fibreTrace (testPotential n C D δ h t) x = 0 := by
  rw [hh.test_trace ht hx F]
  exact traceValue_zero hn _ _ _ _ _ (log_le_log hδ hhx)

/-- The estimates separate the smooth error from the positive trace.
The last lower bound is independent of the fibre parameter. -/
theorem pointwise_test (hh : S.DivisorFunction i h) (hn : 0 < n) (hB : 1 < B)
    (hC : 0 < C) (hgap : traceBound n B < C * (B ^ 2)⁻¹)
    (hδ : 0 < δ) (hsmall : B ^ 3 * δ ≤ 1)
    (ht : t ≠ 0) (hx : x ∈ S.fibre t) (hl : exp (-D) * ‖t‖ ^ 2 ≤ h x)
    (hb : G.LogBounds h B x) :
    let v := testPotential n C D δ h t
    (-(traceBound n B / 3)) ≤ G.fibreTrace v x ∧
    (δ ≤ h x → G.fibreTrace v x = 0) ∧
    (threshold n B * ‖t‖ ^ 2 ≤ h x → 0 ≤ G.fibreTrace v x) ∧
    (threshold n B * ‖t‖ ^ 2 ≤ h x → h x ≤ δ / 2 →
      (C * (B ^ 2)⁻¹ - traceBound n B) * speedFloor n C D (log δ) (log 2)
        ≤ G.fibreTrace v x) := by
  obtain ⟨F, hF⟩ := hb
  have ha : 0 < (B ^ 2)⁻¹ := by have := zero_lt_one.trans hB; positivity
  have hk := traceBound_pos hn hB
  have hzero := fun hhi => hh.trace_zero hn ht hx F hδ hhi C D
  dsimp only
  by_cases hhi : δ ≤ h x
  · rw [hzero hhi]
    exact ⟨by linarith, fun _ => rfl, fun _ => le_rfl, fun _ hs => by linarith⟩
  have hb' := zero_lt_one.trans hB
  obtain ⟨hK, hE⟩ := hF ((mul_le_mul_of_nonneg_left (le_of_not_ge hhi)
    (pow_nonneg hb'.le 3)).trans hsmall)
  rw [show S.π x = t from hx] at hE
  rw [hh.test_trace ht hx F]
  refine ⟨traceValue_lower_bound hn hC _ hk.le (log_lower (norm_pos_iff.mpr ht) hl)
      (frameEnergy_nonneg _ _ _) hK, fun hhi' => (hhi hhi').elim,
    fun hlow => traceValue_nonneg hn hC _ _ ha hgap.le (hE hlow) hK, ?_⟩
  intro hlow hband
  have hlog := log_le_log (hh.positive_on_fibre ht hx) hband
  rw [log_div hδ.ne' (by norm_num)] at hlog
  exact traceValue_band_ge hn hC D ha hgap (hE hlow) hK (log_pos (by norm_num)) hlog

end DivisorFunction
end UniformSkoda.Snc.Family
