module

public import UniformSkoda.Integration.Chart
public import UniformSkoda.Integration.ChangeMeasure

/-!
# Global weak integration by parts on a nonzero fibre

Li §2.3. Pull each partitioned test back to a graph and sum the
distributional inequalities. The graph cover also detects all poles
modulo a set of zero metric volume.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Distributions

namespace UniformSkoda.Snc.Family.AmbientMetric

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} {S : Family E X I (n + 1)} {G : S.AmbientMetric}
    {t : ℂ} {u : X → EReal} {f : X → ℝ} {μ : Measure X}
    (hg : G.HasPotentials) (ht : t ≠ 0) (hμ : G.IsVolumeAt t μ)
    (D : S.GraphPartition t (G.TestDomain t))
    (hu : ∀ (P : S.Polydisc) (V : Frame X), V ∈ S.frames →
      MapsTo P.map (closedBall 0 1) V.domain → P.GraphPsh V t u)

include ht hμ D hu

theorem ae_toReal : ∀ᵐ x ∂μ, ((u x).toReal : EReal) = u x := by
  have hf : ∀ᵐ x ∂μ, x ∈ S.fibre t := ae_iff.mpr hμ.support
  have h (j : Fin D.n) : ∀ᵐ x ∂μ, x ∈ (D.P j).graphParam t '' (D.P j).graphDomain t →
      ((u x).toReal : EReal) = u x := by
    have hm : MeasurableSet ((D.P j).graphParam t '' (D.P j).graphDomain t) :=
      (G.volumeChart (D.P j) t).measurable_target
    rw [← ae_restrict_iff' hm]
    apply hμ.ae_graph (D.P j) ht
    have hd := D.admissible j
    exact (hu (D.P j) (D.V j) hd.1 hd.2.1).ae_finite.mono
      fun _ hx => EReal.coe_toReal hx.1 hx.2
  filter_upwards [hf, ae_all_iff.mpr h] with x hx hfin
  obtain ⟨j, hj⟩ : ∃ j, D.f j x ≠ 0 := by
    by_contra! hn
    have he := D.sum x hx
    simp [hn] at he
  exact hfin j (image_mono ((D.compact_subset j).trans (D.subset j)) (D.support j x hx hj))

include hg

private theorem pairing_piece (hf : S.SmoothAlong t f)
    (hpos : ∀ x ∈ S.fibre t, 0 ≤ f x) (j : Fin D.n) :
    Integrable (G.pairing t u (D.f j * f)) μ ∧
    0 ≤ ∫ x, G.pairing t u (D.f j * f) x ∂μ := by
  have hd := D.admissible j
  have hp := pairing_graph hg ht (D.P j) hd (hu _ _ hd.1 hd.2.1) (D.smooth_mul j hf)
    (D.piece j f hf) (D.piece_nonneg j hf hpos)
    (tsupport_mul_subset_left.trans (D.σ_tsupport_subset j))
    (fun z hz => congrArg (· * f ((D.P j).graphParam t z)) (D.σ_eq j hz))
  have hi := hμ.integrable_integral_graph (D.P j) ht (G.pairing t u (D.f j * f))
    (fun _ hx => D.pairing_off j G u f hx.1 hx.2) hp.1
  exact ⟨hi.1, hi.2.symm ▸ hp.2⟩

/-- The distributional trace of the corrected potential is positive on
nonnegative smooth tests. The uncorrected potential may have poles. -/
theorem pairing_nonneg (hf : S.SmoothAlong t f) (hpos : ∀ x ∈ S.fibre t, 0 ≤ f x) :
    Integrable (G.pairing t u f) μ ∧ 0 ≤ ∫ x, G.pairing t u f x ∂μ := by
  have hp := pairing_piece hg ht hμ D hu hf hpos
  have hsum : G.pairing t u f =ᵐ[μ]
      (fun x => ∑ j, G.pairing t u (D.f j * f) x) := by
    have hmem : ∀ᵐ x ∂μ, x ∈ S.fibre t := ae_iff.mpr hμ.support
    exact hmem.mono fun _ hx => D.pairing_sum G u hf hx
  rw [integrable_congr hsum, integral_congr_ae hsum,
    integral_finsetSum _ (fun j _ => (hp j).1)]
  exact ⟨integrable_finsetSum _ (fun j _ => (hp j).1),
    Finset.sum_nonneg fun j _ => (hp j).2⟩

end UniformSkoda.Snc.Family.AmbientMetric
