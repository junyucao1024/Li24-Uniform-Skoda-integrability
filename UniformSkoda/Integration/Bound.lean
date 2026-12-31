module

public import UniformSkoda.Integration.Global
public import UniformSkoda.TestFunction.VolumeBound

/-!
# A uniform bound on the signed integral in Proposition 2.4

Apply positivity to the test and its complement, whose sum is the
constant `logLength t`. The total mass of the resulting distribution is
controlled by the volume of the unscaled background metric.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda.TestFunction
open scoped Topology ContDiff ENNReal

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {G : S.AmbientMetric} {t : ℂ} {f : X → ℝ} {x : X}

theorem SmoothAlong.sub_const_left (hf : S.SmoothAlong t f) (a : ℝ) :
    S.SmoothAlong t (fun y => a - f y) :=
  fun P _ hz hx => contDiffAt_const.sub (hf P hz hx)

theorem SmoothAlong.continuousOn (hf : S.SmoothAlong t f)
    (hcov : ∀ x ∈ S.fibre t, ∃ P : S.Polydisc, P.Framed ∧
      x ∈ P.graphParam t '' P.graphDomain t) : ContinuousOn f (S.fibre t) := by
  intro y hy
  obtain ⟨P, _, z, hz, rfl⟩ := hcov y hy
  have hs := P.source (ball_subset_closedBall (P.graph_mem hz))
  have hm := P.map.map_source hs
  have hd : ContinuousAt (f ∘ P.map) (P.map.symm (P.map (P.graph t z))) := by
    rw [P.map.left_inv hs]
    exact (hf P (P.graph_mem hz) hy).continuousAt
  apply ContinuousAt.continuousWithinAt
  apply (hd.comp (P.map.continuousAt_symm hm)).congr_of_eventuallyEq
  exact (P.map.open_target.eventually_mem hm).mono fun w hw =>
    congrArg f (P.map.right_inv hw).symm

namespace AmbientMetric

theorem fibreTrace_const_sub (G : S.AmbientMetric) (hf : S.SmoothAlong t f)
    (hx : x ∈ S.fibre t) (a : ℝ) :
    G.fibreTrace (fun y => a - f y) x = -G.fibreTrace f x := by
  classical
  by_cases h : Nonempty (G.UnitFrame x)
  · let F : G.UnitFrame x := Classical.choice h
    have hF : F.chart.map F.z ∈ S.fibre t := by rwa [F.atPoint]
    have hd : ContDiffAt ℝ 2 (f ∘ F.chart.map) F.z :=
      (hf F.chart F.inside hF).of_le (by simp)
    have he : ContDiffAt ℝ 2 ((fun y => a - f y) ∘ F.chart.map) F.z :=
      ((hf.sub_const_left a) F.chart F.inside hF).of_le (by simp)
    rw [eq_neg_iff_add_eq_zero, fibreTrace_eq F _ he, fibreTrace_eq F _ hd,
      ← leviTrace_add he hd]
    have e : ((fun y => a - f y) ∘ F.chart.map) + (f ∘ F.chart.map) = fun _ => a := by
      ext
      simp
    rw [e]
    simp [leviTrace, levi, second]
  · simp [fibreTrace, h]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {u : X → EReal}

/-- Both sides of the distributional trace bound have the same scale.
The real Levi convention supplies the factor `4 * n`. -/
theorem abs_integral_trace (hg : G.HasPotentials) (ht : t ≠ 0)
    (hL : 0 < logLength t) (hμ : G.IsVolumeAt t μ) (hc : IsCompact (S.fibre t))
    (hcov : ∀ x ∈ S.fibre t, ∃ P : S.Polydisc, P.Framed ∧
      x ∈ P.graphParam t '' P.graphDomain t)
    (D : S.GraphPartition t (G.TestDomain t))
    (hu : ∀ (P : S.Polydisc) (V : Frame X), V ∈ S.frames →
      MapsTo P.map (closedBall 0 1) V.domain → P.GraphPsh V t u)
    (hf : S.SmoothAlong t f) (hb : ∀ x ∈ S.fibre t, f x ∈ Icc 0 (logLength t)) :
    Integrable (fun x => (u x).toReal * G.fibreTrace f x) μ ∧
      |∫ x, (u x).toReal * G.fibreTrace f x ∂μ| ≤ μ.real univ * (4 * n) := by
  let g (x : X) := logLength t - f x
  let c (x : X) := (logLength t)⁻¹ * (f x * (4 * n))
  have hp := pairing_nonneg hg ht hμ D hu hf (fun x hx => (hb x hx).1)
  have hq := pairing_nonneg hg ht hμ D hu (hf.sub_const_left (logLength t))
    (fun x hx => sub_nonneg.mpr (hb x hx).2)
  have hmem : ∀ᵐ x ∂μ, x ∈ S.fibre t := ae_iff.mpr hμ.support
  have he : G.pairing t u f + G.pairing t u g =ᵐ[μ] (fun _ => (4 : ℝ) * n) := by
    filter_upwards [hmem] with x hx
    simp only [Pi.add_apply, pairing, g, G.fibreTrace_const_sub hf hx]
    field_simp
    ring
  have hadd := integral_congr_ae he
  rw [integral_add' hp.1 hq.1, integral_const, smul_eq_mul] at hadd
  have hi : Integrable c μ := by
    have hcc : ContinuousOn c (S.fibre t) :=
      continuousOn_const.mul ((hf.continuousOn hcov).mul continuousOn_const)
    rw [← hμ.restrict_fibre]
    exact hcc.integrableOn_compact hc
  have hc₀ : 0 ≤ ∫ x, c x ∂μ := integral_nonneg_of_ae
    (hmem.mono fun x hx => mul_nonneg (inv_nonneg.mpr hL.le)
      (mul_nonneg (hb x hx).1 (by positivity)))
  have hc₁ : (∫ x, c x ∂μ) ≤ μ.real univ * (4 * n) := by
    rw [← smul_eq_mul, ← integral_const]
    apply integral_mono_ae hi (integrable_const _)
    filter_upwards [hmem] with x hx
    have he' := (hb x hx).2
    unfold c
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) ((inv_mul_le_iff₀ hL).mpr (by simpa using he'))
  have hu' : (fun x => (u x).toReal * G.fibreTrace f x) = G.pairing t u f - c := by
    ext
    simp [pairing, c]
  rw [hu', integral_sub' hp.1 hi]
  exact ⟨hp.1.sub hi, abs_le.mpr ⟨by linarith [hp.2], by linarith [hq.2]⟩⟩

/-- One signed bound works before the smooth test has been chosen.
In particular its constant is independent of the component, any tube
parameters and the normalized potential. -/
theorem HasPotentials.uniform_bound (hg : G.HasPotentials) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      (∀ᵐ x ∂G.volume t, ((u x).toReal : EReal) = u x) ∧
      ∀ f, S.SmoothAlong t f → (∀ x ∈ S.fibre t, f x ∈ Icc 0 (logLength t)) →
        Integrable (fun x => (u x).toReal * G.fibreTrace f x) (G.volume t) ∧
        |∫ x, (u x).toReal * G.fibreTrace f x ∂G.volume t| ≤ B := by
  obtain ⟨M, hM, hb⟩ := G.exists_volume_bound
  refine ⟨M * (4 * n) + 1, by positivity, ?_⟩
  filter_upwards [hb, self_mem_nhdsWithin, G.eventually_isVolumeAt,
    S.model.eventually_isCompact_fibre, S.eventually_graphPsh, S.eventually_framed_graph_cover,
    tendsto_logLength.eventually (eventually_gt_atTop 0)] with t hmass ht hμ hc hp hcov hL
  have ht' : t ≠ 0 := ht
  obtain ⟨D⟩ := exists_testPartition hg ht' hc hcov
  let := G.volume_finite t
  intro u hu
  refine ⟨ae_toReal ht' hμ D (hp u hu), ?_⟩
  intro f hf hfb
  obtain ⟨hi, he⟩ := abs_integral_trace hg ht' hL hμ hc hcov D (hp u hu) hf hfb
  have hreal : (G.volume t).real univ ≤ M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq (ENNReal.toReal_ofReal hM.le)
  exact ⟨hi, he.trans ((mul_le_mul_of_nonneg_right hreal (by positivity)).trans
    (le_add_of_nonneg_right zero_le_one))⟩

end AmbientMetric
end UniformSkoda.Snc.Family
