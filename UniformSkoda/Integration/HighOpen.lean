module

public import UniformSkoda.Integration

/-!
# A high point in a prescribed open set from integration by parts

Li §§2.3–2.4, from Proposition 2.4 to the starting points for the
logarithmic comparison. A fixed ball in a one-branch chart has a
uniformly positive volume. The integral bound on its regular region
therefore gives a finite high value of the original singular potential.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped ENNReal Topology

namespace UniformSkoda.Integration

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {D T : Set X}
  {C m : ℝ} {u : X → EReal}

/-- A lower bound for the integral of a nonpositive function forces a
finite high value on each prescribed subset of sufficiently large mass. -/
theorem finite_high_point_on_subset (hD : MeasurableSet D) (hT : MeasurableSet T)
    (hs : T ⊆ D) (hm : 0 < m) (hμ : ENNReal.ofReal m ≤ μ T)
    (hn : ∀ x ∈ D, u x ≤ 0) (hf : ∀ᵐ x ∂μ, ((u x).toReal : EReal) = u x)
    (hi : IntegrableOn (fun x => (u x).toReal) D μ)
    (hc : -C ≤ ∫ x in D, (u x).toReal ∂μ) :
    ∃ x ∈ T, ((u x).toReal : EReal) = u x ∧ ((-((C + 1) / m) : ℝ) : EReal) ≤ u x := by
  have hv : ENNReal.ofReal m ≤ μ.restrict D T := by
    rwa [Measure.restrict_apply hT, inter_eq_left.mpr hs]
  have hi' : Integrable (fun x => (u x).toReal * 1) (μ.restrict D) := by
    simpa only [mul_one, IntegrableOn] using hi
  have hneg : (∫ x in D, max (-((u x).toReal * 1)) 0 ∂μ) ≤ C := by
    calc
      _ = ∫ x in D, -(u x).toReal ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hD] with x hx
        rw [mul_one, max_eq_left (neg_nonneg.mpr (EReal.toReal_nonpos (hn x hx)))]
      _ ≤ C := by rw [integral_neg]; linarith
  obtain ⟨x, hx, hfx, hhigh⟩ := transfer_finite_point (μ := μ.restrict D)
    (u := u) (A := fun _ => 1) zero_lt_one hm zero_lt_one hT hv (fun _ _ => le_rfl)
    (ae_restrict_of_ae (ae_restrict_of_ae hf)) hi' hneg
  exact ⟨x, hx, hfx, by simpa only [mul_one, neg_div] using hhigh⟩

end UniformSkoda.Integration

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d n : ℕ}

/-- A one-branch chart whose whole closed image is inside the prescribed
open set. Its centre may differ from the original point at a crossing. -/
theorem exists_regular_chart_in_open (S : Family E X I d) {W : Set X}
    (ho : IsOpen W) (hne : (S.fibre 0 ∩ W).Nonempty) :
    ∃ (i : I) (P : S.Polydisc), P.Framed ∧ P.p = 0 ∧ P.labels = {i} ∧ P.closedImage ⊆ W := by
  obtain ⟨x, hx, hxW⟩ := hne
  obtain ⟨Q, _, hQ⟩ := S.exists_framed hx
  let i := Q.label none
  have hi : x ∈ S.component i := by
    rw [← hQ, Q.branches 0 (mem_closedBall_self zero_le_one)]
    exact ⟨none, rfl, rfl⟩
  obtain ⟨y, hyW, he⟩ := S.exists_exact_in_open (j := i) ho ⟨x, hi, hxW⟩
  have hy := S.vertical i ((he i).mpr rfl)
  obtain ⟨V, hV, hyV⟩ := S.covered y hy
  obtain ⟨P, hP, hp⟩ := S.exists_polydisc hy
    (inter_mem (V.isOpen.mem_nhds hyV) (ho.mem_nhds hyW))
  have hl : P.labels = {i} := by
    ext j
    rw [P.mem_labels_iff, hP, he, Finset.mem_singleton]
  refine ⟨i, P, ⟨V, hV, fun _ hz => (hp hz).1⟩, P.p_eq_zero_of_singleton hl, hl, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hp hz).2

variable [Fintype I] [MeasurableSpace X] [BorelSpace X]
    {S : Family E X I (n + 1)} {G : S.AmbientMetric}

namespace AmbientMetric.HasPotentials

/-- A finite high point in any given open set meeting the central fibre.
The proof uses the integral assertion of Proposition 2.4 on a single branch. -/
theorem finite_high_in_open (hg : G.HasPotentials)
    (hc : ∀ i, IsPreconnected (S.component i)) {W : Set X} (ho : IsOpen W)
    (hne : (S.fibre 0 ∩ W).Nonempty) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∃ x ∈ S.fibre t ∩ W, ((u x).toReal : EReal) = u x ∧ ((-H : ℝ) : EReal) ≤ u x := by
  obtain ⟨i, P, hP, hp, hl, hW⟩ := S.exists_regular_chart_in_open ho hne
  obtain ⟨δ, hδ, hreg⟩ := P.eventually_region_of_labels hl
  obtain ⟨ε, hε, hprop⟩ := proposition_2_4_all_radii hg hc
  obtain ⟨ρ, hρ, hs⟩ := S.exists_adapted_radii (lt_min hε hδ)
  obtain ⟨C, hC, hbound⟩ := hprop ρ hρ fun J => (hs J).trans (min_le_left _ _)
  obtain ⟨m, hm, hmass⟩ := G.positiveRegularVolume.patch_lower_bound P hP hp
  have htube := hreg ρ fun J => ⟨hρ.1 J, (hs J).trans (min_le_right _ _)⟩
  refine ⟨(C + 1) / m, by positivity, ?_⟩
  filter_upwards [hbound, hmass, eventually_nhdsWithin_of_eventually_nhds
    ((P.eventually_regularBall_subset hp).and htube)] with t hb hv ht
  intro u hu
  obtain ⟨hf, hu'⟩ := hb.2.2 u hu
  obtain ⟨_, hi, hle⟩ := hu' i
  have hpatch := P.regularPatch_subset hp ht.1
  have hsub : P.regularPatch t ⊆ S.fibre t ∩ S.region ρ {i} :=
    fun _ hx => ⟨(hpatch hx).1, ht.2 (hpatch hx)⟩
  have hD : MeasurableSet (S.fibre t ∩ S.region ρ {i}) :=
    (S.model.isClosed_fibre t).measurableSet.inter (S.isOpen_region ρ _).measurableSet
  have hn : ∀ x ∈ S.fibre t ∩ S.region ρ {i}, u x ≤ 0 :=
    fun _ hx => (le_sSup (mem_image_of_mem u hx.1)).trans_eq hu.2.1
  obtain ⟨x, hx, hfx, hhigh⟩ := Integration.finite_high_point_on_subset hD
    (P.isCompact_regularPatch hp ht.1).measurableSet hsub hm hv hn hf hi hle
  exact ⟨x, ⟨(hpatch hx).1, hW (hpatch hx).2⟩, hfx, hhigh⟩

/-- Uniform starting point for comparison inside the chosen chart. -/
theorem high_in_open (hg : G.HasPotentials)
    (hc : ∀ i, IsPreconnected (S.component i)) {W : Set X} (ho : IsOpen W)
    (hne : (S.fibre 0 ∩ W).Nonempty) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∃ x ∈ S.fibre t ∩ W, ((-H : ℝ) : EReal) ≤ u x := by
  obtain ⟨H, hH, h⟩ := hg.finite_high_in_open hc ho hne
  refine ⟨H, hH.le, ?_⟩
  filter_upwards [h] with t ht
  intro u hu
  obtain ⟨x, hx, _, he⟩ := ht u hu
  exact ⟨x, hx, he⟩

end AmbientMetric.HasPotentials
end UniformSkoda.Snc.Family
