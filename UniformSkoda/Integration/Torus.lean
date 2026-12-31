module

public import UniformSkoda.Integration.AllSlices
public import UniformSkoda.Modification.LogPoint
public import UniformSkoda.Integration.AverageBox
public import UniformSkoda.Torus.Correction

/-!
# The barycentre step in Li's Lemma 2.6

A uniform L¹ bound on a single box around the barycentre is enough
for every torus average. The main argument uses the open exceptional
stratum on a normalized semistable model and Proposition 2.4 there.
The independent propagation argument on the original family remains
available as `centreBound_direct`.
-/

public section
noncomputable section

open Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d} {c : Chart X}

/-- L¹ control of just the box whose centre has all `p+1` depths
equal, in the original chart and for the uncorrected potential. -/
@[expose] def CentreBound (S : Family E X I d) (c : Chart X) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
    (∫⁻ z in logBox c.p c.q,
      (u (c.lift t (shift c.q (Comparison.centre c.p (c.length t)) + z))).abs) ≤ ENNReal.ofReal A

namespace CentreBound

/-- Logarithmic convexity spreads the estimate on the one central box
to the average on each complete torus, at all depths at once. -/
theorem meanDeficit (h : S.CentreBound c) (hc : c ∈ S.model.atlas) {P : ℝ}
    (hP : ∀ z ∈ closedBall 0 1, |c.pot z| ≤ P) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ r, Inside (c.length t) r →
        Torus.meanDeficit (c.coordinatePotential t u) P (1/4) (-r) ≤ ENNReal.ofReal B := by
  obtain ⟨A, -, ha⟩ := h
  obtain ⟨B, hB, hd⟩ := c.meanDeficit_of_centre_l1 P A
  refine ⟨B, hB, ?_⟩
  filter_upwards [ha, self_mem_nhdsWithin, tendsto_logLength.eventually (eventually_ge_atTop 1),
    c.eventually_length ((2 * (c.p : ℝ) + 3) * ((c.p : ℝ) + 1))] with t h ht hL hT
  intro u hu
  exact hd S.model hc t ht hL hT.1 u (hu.model ht) hP (h u hu)

/-- The actual average of the corrected PSH function in Lemma 2.2
has a uniform two-sided bound throughout the truncated simplex. -/
theorem torus_average (h : S.CentreBound c) (hc : c ∈ S.model.atlas) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ r, Inside (c.length t) r →
        (Torus.average (c.coordinatePotential t u) (1/4) (-r)).abs ≤ ENNReal.ofReal C := by
  obtain ⟨P, hp, hP⟩ := c.exists_potential_bound
  obtain ⟨B, hb, hm⟩ := h.meanDeficit hc hP
  refine ⟨P + B, by positivity, ?_⟩
  filter_upwards [hm, self_mem_nhdsWithin, tendsto_logLength.eventually (eventually_ge_atTop 1)]
    with t hd ht hL
  intro u hu r hr
  exact Chart.average_bound hc ht hL (hu.model ht) hp hP hr hb.le (hd u hu r hr)

/-- Integrating the torus means on an arbitrary admissible radial
box gives the L¹ bound of Lemma 2.6 for the uncorrected potential. -/
theorem abs_boxes (h : S.CentreBound c) (hc : c ∈ S.model.atlas) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ r, (∀ i, (c.p : ℝ) + 2 ≤ depth (c.length t) r i) →
        (∫⁻ z in logBox c.p c.q, (u (c.lift t (shift c.q r + z))).abs) ≤ ENNReal.ofReal A := by
  obtain ⟨P, -, hP⟩ := c.exists_potential_bound
  obtain ⟨B, hb, hm⟩ := h.meanDeficit hc hP
  have hv := logBox_volume_lt_top c.p c.q
  refine ⟨B * (volume (logBox c.p c.q)).toReal,
    mul_pos hb (ENNReal.toReal_pos (logBox_volume_pos _ _).ne' hv.ne), ?_⟩
  filter_upwards [hm, self_mem_nhdsWithin, tendsto_logLength.eventually (eventually_ge_atTop 1)]
    with t hd ht hL
  intro u hu r hr
  rw [ENNReal.ofReal_mul hb.le, ENNReal.ofReal_toReal hv.ne]
  have hu' := hu.model ht
  have hv' := (Chart.isPsh_iff_coordinate ht).mp (hu'.2.2 c hc)
  exact (Chart.boxDeficit_bounds hc ht hL hu' hP hr).1.trans
    (Torus.boxDeficit_le_of_mean (div_ne_zero ht c.a_ne) hv'
      (Chart.coordinatePotential_le hc hL hu' hP) (hd u hu) hr)

/-- The same central input supplies the point needed to start a
fixed-domain Skoda estimate on each translated logarithmic scale. -/
theorem slice_point (h : S.CentreBound c) (hc : c ∈ S.model.atlas) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ r, Inside (c.length t) r → SlicePoint (u ∘ c.lift t) r (-H) := by
  obtain ⟨P, -, hP⟩ := c.exists_potential_bound
  obtain ⟨B, hb, hm⟩ := h.meanDeficit hc hP
  refine ⟨B + 1, by positivity, ?_⟩
  filter_upwards [hm, self_mem_nhdsWithin, tendsto_logLength.eventually (eventually_ge_atTop 1)]
    with t hd ht hL
  intro u hu r hr
  exact Chart.slicePoint_of_meanDeficit ht hL hr hP hb.le (hd u hu r hr)

end CentreBound

end UniformSkoda.Snc.Family

namespace UniformSkoda.Snc.Family.AmbientMetric.HasPotentials

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {G : S.AmbientMetric} {c : Chart X}

/-- Lemma 2.6, central estimate. The high point in the fixed box
comes from Proposition 2.4 on the auxiliary model. The local L¹ theorem
is used only after descending to the original chart. -/
theorem centreBound (hg : G.HasPotentials) (hc : c ∈ S.model.atlas) : S.CentreBound c := by
  obtain ⟨H,_,hs⟩ := Toroidal.high_in_central_box hg hc
  obtain ⟨P,hp,hP⟩ := c.exists_potential_bound
  obtain ⟨A,hA,hbox⟩ := Integration.box_l1_from_box c.p c.q hp H
  refine ⟨A,hA,?_⟩
  filter_upwards [self_mem_nhdsWithin,tendsto_logLength.eventually (eventually_ge_atTop 1),
    c.eventually_length ((2 * (c.p : ℝ) + 3) * ((c.p : ℝ) + 1)),hs] with t ht hL hT hs'
  intro u hu
  exact hbox (c.length t) (logLength t) hL (u ∘ c.lift t)
    ((hu.model ht).tubePsh ht hc hP) _ (Torus.centre_depth hT.1) (hs' u hu)

/-- Independent proof on the original family by collar propagation. -/
theorem centreBound_direct (hg : G.HasPotentials) (hc : c ∈ S.model.atlas) :
    S.CentreBound c := by
  obtain ⟨H, -, hs⟩ := hg.uniform_slice_point c hc
  obtain ⟨P, hp, hP⟩ := c.exists_potential_bound
  obtain ⟨A, hA, hbox⟩ := Integration.box_l1_at c.p c.q hp H
  refine ⟨A, hA, ?_⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_logLength.eventually (eventually_ge_atTop 1),
    c.eventually_length ((2 * (c.p : ℝ) + 3) * ((c.p : ℝ) + 1)), hs] with t ht hL hT hslice
  intro u hu
  have hr := Torus.centre_depth hT.1
  exact hbox (c.length t) (logLength t) hL (u ∘ c.lift t)
    ((hu.model ht).tubePsh ht hc hP) (c.lift_angular t u) _ hr
    (hslice u hu _ (fun i => le_trans (by linarith [Nat.cast_nonneg (α := ℝ) c.p]) (hr i)))

/-- The two-sided bound on the convex average in the proof of
Lemma 2.6, including the central torus and singular potentials. -/
theorem uniform_torus_average (hg : G.HasPotentials) (hc : c ∈ S.model.atlas) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ r, Inside (c.length t) r →
        (Torus.average (c.coordinatePotential t u) (1/4) (-r)).abs ≤ ENNReal.ofReal C :=
  (hg.centreBound hc).torus_average hc

end UniformSkoda.Snc.Family.AmbientMetric.HasPotentials
