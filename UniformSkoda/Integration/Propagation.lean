module

public import UniformSkoda.TestFunction
public import UniformSkoda.Integration.Bound
public import UniformSkoda.Integration.BallChain
public import UniformSkoda.Integration.Initial
public import UniformSkoda.Integration.DualGraph
public import UniformSkoda.Integration.Transfer

/-!
# Propagation of the estimate along the dual graph

Yang Li, §2.3. The initial vertex is allowed to depend on the parameter
and the potential. A ball chain turns its near-maximum into an integral
bound. A test attached to the source vertex then transfers a lower bound
to every neighbour. Only the finite dual graph enters the iteration.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X] [BorelSpace X]
    {d n : ℕ}

section Chain

variable {S : Family E X I d} {μ : ℂ → Measure X} {ρ : Finset I → ℝ}

/-- Uniformize the finitely many chains before choosing a vertex. -/
theorem RegularVolume.ballChain_all (hμ : S.RegularVolume μ) (hρ : S.AdaptedRadii ρ)
    (hc : ∀ i, IsPreconnected (S.component i)) (A : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u → ∀ i,
      ((-A : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) →
      IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (μ t) ∧
        -B ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂μ t := by
  choose B _ hb using fun i => hμ.ballChain_l1 hρ (hc i) A
  obtain ⟨M, hM⟩ := (finite_range B).bddAbove
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventually_all.mpr hb] with t ht
  intro u hu i hi
  obtain ⟨hint, he⟩ := ht i u hu hi
  exact ⟨hint, (neg_le_neg ((hM (mem_range_self i)).trans (le_max_right _ _))).trans he⟩

end Chain

variable {S : Family E X I (n + 1)} {G : S.AmbientMetric} {i j : I}

omit [Fintype I] [MeasurableSpace X] [BorelSpace X] in
private theorem pos_dim_of_meet (hne : i ≠ j)
    (hadj : (S.component i ∩ S.component j).Nonempty) : 0 < n := by
  obtain ⟨x, hi, hj⟩ := hadj
  obtain ⟨_, _, _, J, label, _, _, _, _, he⟩ := S.simple x (S.vertical i hi)
  obtain ⟨a, ha, _⟩ := (he.self_of_nhds.2 i).mp hi
  obtain ⟨b, hb, _⟩ := (he.self_of_nhds.2 j).mp hj
  by_contra! hn
  obtain rfl := Nat.eq_zero_of_le_zero hn
  exact hne (ha.symm.trans ((congrArg label (Subtype.ext (Fin.ext (by omega)))).trans hb))

/-- A single choice of tube threshold for the ordered pair of
components. Each subsequent bound is independent of `t` and `u`. -/
theorem AmbientMetric.HasPotentials.step (hg : G.HasPotentials)
    (hc : IsPreconnected (S.component i)) (j : I) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : Finset I → ℝ, S.AdaptedRadii ρ →
      (∀ J, ρ J ≤ ε) → i ≠ j → (S.component i ∩ S.component j).Nonempty →
      ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        ∀ u, S.Normalized t u →
          ((-A : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) →
          ((-B : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {j})) := by
  by_cases hn : 0 < n
  · obtain ⟨h, hh, htest⟩ := lemma_2_1 hn G i
    obtain ⟨C, D, δ, C₂, C₃, _, C₅, ε, _, _, _, _, _, h₂, h₃, _, h₅, hε, hv⟩ :=
      htest 1 zero_lt_one
    refine ⟨ε, hε, ?_⟩
    intro ρ hρ hs hne hadj A _
    obtain ⟨B, hB, hb⟩ := G.positiveRegularVolume.regularVolume.ballChain_l1 hρ hc A
    obtain ⟨L, hL, hl⟩ := hg.uniform_bound
    refine ⟨(L + C₅ * B + 1) / (C₂ * C₃), by positivity, ?_⟩
    filter_upwards [hv ρ (fun J => ⟨hρ.1 J, hs J⟩), hb, hl, G.eventually_isVolumeAt,
      self_mem_nhdsWithin] with t hvt hbt hlt hμ ht
    intro u hu hsup
    obtain ⟨hfin, hpair⟩ := hlt u hu
    obtain ⟨hi, he⟩ := hpair _ (hh.test_smoothAlong ht C D δ)
      (fun x hx => ⟨(hvt.1 x hx).2.2.1, (hvt.1 x hx).2.2.2.1⟩)
    obtain ⟨hi', he'⟩ := hbt u hu hsup
    rw [← neg_div]
    exact hvt.transfer_sup h₂ h₃ h₅.le hμ.support hu hfin hi
      (abs_le.mp he).1 hi' he' j hne hadj
  · exact ⟨1, zero_lt_one, fun _ _ _ hne hadj =>
      (hn (pos_dim_of_meet hne hadj)).elim⟩

/-- The supremum half of (3). All sufficiently small adapted systems
of radii work. The eventual bound may depend on those radii. -/
theorem AmbientMetric.HasPotentials.all_sup (hg : G.HasPotentials)
    (hc : ∀ i, IsPreconnected (S.component i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : Finset I → ℝ, S.AdaptedRadii ρ → (∀ J, ρ J ≤ ε) →
      ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u → ∀ j,
        ((-B : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {j})) := by
  obtain ⟨δ, hδ, hi⟩ := S.initial_sup
  choose ε he hstep using fun i j => hg.step (hc i) j
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, r ≤ ε i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (he i j))
  obtain ⟨r, hr₀, hrδ, hrε⟩ := ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y from
    self_mem_nhdsWithin).and ((eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds hδ)).and hr)).exists
  refine ⟨r, hr₀, ?_⟩
  intro ρ hρ hs
  obtain ⟨A, hA, ha⟩ := hi ρ (fun J => ⟨hρ.1 J, (hs J).trans hrδ⟩)
  apply S.eventually_uniform_of_adjacent (H := S.Normalized)
    (P := fun t u i C => ((-C : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})))
    _ hA ha
  · exact fun i j => hstep i j ρ hρ fun J => (hs J).trans (hrε i j)
  · intro t u _ i a b hab h
    exact (EReal.coe_le_coe_iff.mpr (neg_le_neg hab)).trans h

end UniformSkoda.Snc.Family
