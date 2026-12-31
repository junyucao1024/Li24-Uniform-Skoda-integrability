module

public import UniformSkoda.Integration.HighOpen
public import UniformSkoda.Snc.Refine
public import UniformSkoda.Scales

/-!
# From the integral estimate on the regular strata to all depths

An alternative approach to Lemma 2.6 of Li, §2.4. Proposition 2.4 supplies a uniformly
high point in the core of the prescribed chart. Use it to bound the
height at one vertex. The quantitative collar argument on that single
component gives points on every angular slice of this same chart.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology

namespace UniformSkoda.Snc.Family.AmbientMetric.HasPotentials

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {G : S.AmbientMetric}

/-- The high point in a given chart only needs a fixed lower bound.
Apply the argument with connected labels to allow arbitrary original
labels, even when several disjoint components have the same name. -/
theorem vertex (hg : G.HasPotentials) {c : Chart X} (hc : c ∈ S.model.atlas) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∃ i, SlicePoint (u ∘ c.lift t) (UniformSkoda.vertex (c.length t) i) (-H) := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  have h0 : c.map 0 ∈ S.fibre 0 := by
    change S.model.π (c.map 0) = 0
    rw [S.model.equation c hc _ (mem_ball_self zero_lt_one)]
    simp
  have hne : (S.refine.fibre 0 ∩ c.small).Nonempty :=
    ⟨_, h0, mem_image_of_mem _ c.zero_mem_interior_coreDomain⟩
  obtain ⟨A, hA, ha⟩ :=
    hg.refine.high_in_open S.refine_component_preconnected c.isOpen_small hne
  obtain ⟨P, hp, hP⟩ := c.exists_potential_bound
  refine ⟨2 * (c.p + 1 : ℝ) * (2 * P + (A + 1)), by positivity, ?_⟩
  filter_upwards [ha, self_mem_nhdsWithin, tendsto_logLength.eventually
    (eventually_ge_atTop 1), c.eventually_length (c.p + 1)] with t ht ht' hL hT
  intro u hu
  obtain ⟨x, ⟨hx, hcx⟩, hv⟩ := ht u ((S.refine_normalized t u).mpr hu)
  have hm : x ∈ S.model.fibre t ∩ c.core := ⟨hx, c.small_subset_core hcx⟩
  rw [S.model.core_eq_image hc ht'] at hm
  obtain ⟨z, hz, rfl⟩ := hm
  have hr : Inside (c.length t) (radial z) := fun j =>
    (show (1 : ℝ) ≤ c.p + 4 by linarith [Nat.cast_nonneg (α := ℝ) c.p]).trans (hz.1 j)
  exact ((hu.model ht').tubePsh ht' hc hP).vertex_of_lower hp hL hT.1 hr ⟨z, rfl, hz.2.2, hv⟩

/-- Quantitative extrapolation from that vertex on its own open
stratum. No induction from a boundary value to a convex lower bound
is used. -/
theorem uniform_slice_point (hg : G.HasPotentials) (c : Chart X) (hc : c ∈ S.model.atlas) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∀ r, Inside (c.length t) r → SlicePoint (u ∘ c.lift t) r (-H) := by
  classical
  obtain ⟨H, hH, hv⟩ := hg.vertex hc
  obtain ⟨s, ha, hs⟩ := S.model.finite_atlas
  have ha' : ∀ d ∈ insert c s, d ∈ S.model.atlas := by
    simpa only [Finset.forall_mem_insert] using And.intro hc ha
  have hs' : S.model.fibre 0 ⊆ ⋃ d ∈ insert c s, d.small := by
    intro x hx
    obtain ⟨d, hd, hy⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨d, Finset.mem_insert_of_mem hd, hy⟩
  apply Model.uniform_slice_point_of_ultrafilter
  intro l t u ht hu
  have hver : ∀ᶠ k in (l : Filter ℕ), ∃ i, SlicePoint (u k ∘ c.lift (t k))
      (UniformSkoda.vertex (c.length (t k)) i) (-H) := by
    filter_upwards [hu, ht.eventually hv] with k h hk
    exact hk _ h
  have hum : ∀ᶠ k in (l : Filter ℕ), S.model.Normalized (t k) (u k) := by
    filter_upwards [hu, ht.eventually self_mem_nhdsWithin] with k h hk
    exact h.model hk
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.mp hver
  obtain ⟨x, hx⟩ := c.patch_nonempty i
  have hx' : (c.patch i ∩ connectedComponentIn S.model.regular x).Nonempty :=
    ⟨x, hx, mem_connectedComponentIn (S.model.patch_regular hc i hx)⟩
  have hm := Finset.mem_insert_self c s
  exact S.model.allSlices_of_height ht hum ha' hs' hH
    (hi.mono fun _ h => ⟨c, hm, i, hx', h⟩) hm hx'

end UniformSkoda.Snc.Family.AmbientMetric.HasPotentials
