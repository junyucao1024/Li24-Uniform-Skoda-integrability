module

public import UniformSkoda.Examples.ConicKahler
public import UniformSkoda.Examples.ConicSupport
public import UniformSkoda.Kahler
public import UniformSkoda.Integration.Estimate

/-!
# The signed integral argument on the conic

The Hermitian coefficient matrices come from the already specified
potentials. Each component admits a test whose trace is strictly positive
on a patch of uniformly positive volume in the other tube. We apply
Proposition 2.4 to the two connected labels and the integration by parts
version of Theorem 2.9 to the same logarithmic probability as before.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Conic

/-- The background Hermitian metric obtained from the explicit potentials. -/
@[expose] def background : S.AmbientMetric := kahler.metric

theorem background_hasPotentials : background.HasPotentials := kahler.hasPotentials

/-- Lemma 2.1 on either of the two projective lines. -/
theorem lemma_2_1 (i : Fin 2) :
    ∃ h : X → ℝ, S.DivisorFunction i h ∧
      Snc.Family.HasGoodTests background background.volume i h :=
  Snc.lemma_2_1 (n := 1) one_pos background i

/-- The positive trace conclusion of Lemma 2.1 is realized in the opposite
tube. The same tests give the signed pairings used in Proposition 2.4. -/
theorem test_pairing {i j : Fin 2} (hij : i ≠ j) {δ₀ ε : ℝ} (hδ₀ : 0 < δ₀) (hε : 0 < ε) :
    ∃ ρ : Finset (Fin 2) → ℝ, S.AdaptedRadii ρ ∧ (∀ J, ρ J ≤ ε) ∧
    ∃ h : X → ℝ, S.DivisorFunction i h ∧
    ∃ b c B : ℝ, 0 < b ∧ 0 < c ∧ 0 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∃ v : X → ℝ, S.SmoothAlong t v ∧
        (∀ x ∈ S.fibre t, v x ∈ Icc 0 (logLength t) ∧
          (δ₀ ≤ h x → v x = 0 ∧ background.fibreTrace v x = 0)) ∧
        (∃ U : Set X, IsCompact U ∧ U ⊆ S.fibre t ∩ S.region ρ {j} ∧
          ENNReal.ofReal b ≤ background.volume t U ∧
          ∀ x ∈ U, b ≤ h x ∧ h x ≤ δ₀ / 2 ∧ c ≤ background.fibreTrace v x) ∧
        ∀ u, S.Normalized t u →
          Integrable (fun x => (u x).toReal * background.fibreTrace v x) (background.volume t) ∧
          |∫ x, (u x).toReal * background.fibreTrace v x ∂background.volume t| ≤ B := by
  obtain ⟨h, hh, htest⟩ := lemma_2_1 i
  obtain ⟨C, D, δ, b, c, _, _, η, _, _, _, _, hδ, hb, hc, _, _, hη, ht⟩ := htest δ₀ hδ₀
  obtain ⟨ρ, hρ, hsmall⟩ := S.exists_adapted_radii (lt_min hε hη)
  obtain ⟨B, hB, hpair⟩ := background_hasPotentials.uniform_bound
  refine ⟨ρ, hρ, fun J => (hsmall J).trans (min_le_left _ _), h, hh, b, c, B, hb, hc, hB, ?_⟩
  have hg := ht ρ fun J => ⟨hρ.1 J, (hsmall J).trans (min_le_right _ _)⟩
  filter_upwards [self_mem_nhdsWithin, hg, hpair] with t ht₀ hv hp
  let v := Snc.Family.testPotential 1 C D δ h t
  have hs : S.SmoothAlong t v := hh.test_smoothAlong ht₀ C D δ
  have hbd : ∀ x ∈ S.fibre t, v x ∈ Icc 0 (logLength t) :=
    fun x hx => ⟨(hv.1 x hx).2.2.1, (hv.1 x hx).2.2.2.1⟩
  refine ⟨v, hs, ?_, ?_, fun u hu => (hp u hu).2 v hs hbd⟩
  · exact fun x hx => ⟨hbd x hx, fun hhx => (hv.1 x hx).2.2.2.2.1 (hδ.trans hhx)⟩
  · obtain ⟨U, hu, hu', hm, hu''⟩ := hv.2 j hij ⟨node, node_mem i, node_mem j⟩
    refine ⟨U, hu, hu', hm, ?_⟩
    intro x hx
    obtain ⟨hl, hr, he⟩ := hu'' x hx
    exact ⟨hl, hr.trans (div_le_div_of_nonneg_right hδ (by norm_num)), he⟩

/-- Equation (3) with the volume induced by the explicit Kähler potentials. -/
theorem tube_integral {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Finset (Fin 2) → ℝ, S.AdaptedRadii ρ ∧ (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧
      (∀ J ∈ S.strata, (S.fibre 0 ∩ S.region ρ J).Nonempty) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        background.IsVolumeAt t (background.volume t) ∧
        (background.volume t).support = S.fibre t ∧
        ∀ u, S.Normalized t u → (∀ᵐ x ∂background.volume t, ((u x).toReal : EReal) = u x) ∧
        ∀ i, ((-C : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) ∧
          IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i})
            (background.volume t) ∧
          -C ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂background.volume t :=
  Snc.proposition_2_4_by_parts background_hasPotentials
    (fun i => (component_connected i).isPreconnected) hε

/-- The probability obeys (4) with one inverse power of the logarithm,
using the lower bound for the mass before normalization. -/
theorem node_probability_density {c : ℝ} (hc : 0 < c) {t : ℂ}
    (hl : ENNReal.ofReal c ≤ nodeChart.patchMeasure t univ)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in S.fibre t, f x ∂nodeChart.patchProbability t) ≤
      ENNReal.ofReal (1 / c / logLength t) *
        ∫⁻ z in cartesianMargin nodeChart.p nodeChart.q (t / nodeChart.a) (1/2),
          polarDensity z * f (nodeChart.param t z) := by
  have he : ENNReal.ofReal (1 / c / logLength t) =
      (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (1 / logLength t) := by
    rw [show 1 / c / logLength t = 1 / c * (1 / logLength t) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hc,
      ENNReal.ofReal_one, one_div]
  rw [Snc.Family.Polydisc.patchProbability, normalizedMeasure, setLIntegral_smul_measure,
    smul_eq_mul, nodeChart.lintegral_patchMeasure t f hf, exponent_zero, pow_one,
    ← mul_assoc, he]
  exact mul_le_mul_left (mul_le_mul_left (ENNReal.inv_le_inv.mpr hl) _) _

private theorem node_exponential_by_parts :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ u, S.Normalized t u →
        (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂nodeChart.patchProbability t) ≤
          ENNReal.ofReal C := by
  refine Snc.theorem_2_9_cover_by_parts background_hasPotentials
    (fun _ => 0) (fun _ => le_rfl) ⟨0, rfl⟩ nodeChart.patchProbability
    ({()} : Finset Unit) (fun _ => nodeChart) (fun _ _ => nodeChart_framed)
    (fun _ _ => univ) (.of_forall fun _ _ _ =>
      mem_iUnion₂.mpr ⟨(), Finset.mem_singleton_self _, mem_univ _⟩) ?_
  intro _ _
  obtain ⟨c, _, hc, _, hmass⟩ := node_mass_bounds
  refine ⟨1/2, 1/c, by norm_num, by norm_num, by positivity, ?_⟩
  filter_upwards [hmass] with t ht
  intro f hf
  simpa only [inter_univ, exponent_zero, pow_one, cartesianMargin, mem_univ, and_true,
    independentWeight, Function.comp_apply, mul_zero, Real.rpow_zero, Finset.prod_const_one,
    ENNReal.ofReal_one, one_mul, Snc.Family.Polydisc.param] using
      node_probability_density hc ht.1 f hf

/-- Theorem 2.9 for the same probability, now using propagation by
integration by parts on the explicit ambient Kähler metric. -/
theorem node_probability_by_parts :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      IsProbabilityMeasure (nodeChart.patchProbability t) ∧
      nodeChart.patchProbability t (S.fibre t)ᶜ = 0 ∧
      ∀ u, S.Normalized t u →
        (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂nodeChart.patchProbability t) ≤
          ENNReal.ofReal C := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := node_exponential_by_parts
  obtain ⟨_, _, hc, _, hmass⟩ := node_mass_bounds
  obtain ⟨ε, hε, hμ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmass)
  refine ⟨min δ ε, α, C, lt_min hδ hε, hα, hC, ?_⟩
  intro t ht ht'
  obtain ⟨hd, he⟩ := lt_min_iff.mp ht'
  obtain ⟨hl, hu⟩ := hμ (y := t) (by rwa [dist_zero_right]) (norm_pos_iff.mp ht)
  exact ⟨normalizedMeasure_probability ((ENNReal.ofReal_pos.mpr hc).trans_le hl)
    (hu.trans_lt ENNReal.ofReal_lt_top), normalizedMeasure_null (nodeChart.patchMeasure_compl t),
    h t ht hd⟩

/-- Every support point can carry a genuine pole with arbitrarily deep
finite tails. The constants are fixed before choosing the fibre or point. -/
theorem node_poles_by_parts :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      let μ := nodeChart.patchProbability t
      IsProbabilityMeasure μ ∧ μ.support.Nonempty ∧ μ.support ⊆ S.fibre t ∧ NoAtoms μ ∧
      ∀ x ∈ μ.support, ∃ u : X → EReal, S.Normalized t u ∧ u x = ⊥ ∧
        μ {y | u y = ⊥} = 0 ∧
        (∫⁻ y in S.fibre t, Skoda.exponentialWeight α (u y) ∂μ) ≤ ENNReal.ofReal C ∧
        ∀ B : ℝ, let A := {y | y ∈ S.fibre t ∧ ⊥ < u y ∧ u y < ((-B : ℝ) : EReal)}
        0 < μ A ∧ μ A ≤ ENNReal.ofReal (C * Real.exp (-(α * B))) := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := node_probability_by_parts
  refine ⟨min δ 1, α, C, lt_min hδ one_pos, hα, hC, ?_⟩
  intro t ht ht' μ
  obtain ⟨hd, h1⟩ := lt_min_iff.mp ht'
  obtain ⟨hprob, hnull, hb⟩ := h t ht hd
  have hL : 0 < logLength t := neg_pos.mpr (Real.log_neg ht h1)
  have hs : IsClosed (S.fibre t) := isClosed_singleton.preimage S.continuous
  refine ⟨hprob, Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ),
    Measure.support_subset_of_isClosed hs hnull, noAtoms_of_estimate hL hnull hα hb, ?_⟩
  intro x hx
  obtain ⟨u, hu, hp⟩ := exists_pole_at hL x
  have hi := hb u hu
  have hn := pole_null hnull hα hu hi
  exact ⟨u, hu, hp, hn, hi, fun B => ⟨finite_sublevel_pos hnull hu hn hx hp (-B),
    finite_sublevel_le hα hu hi B⟩⟩

end UniformSkoda.Examples.Conic
