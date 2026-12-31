module

public import UniformSkoda.Snc.Refine
public import UniformSkoda.Snc.RefineStrata
public import UniformSkoda.Integration.HighOpen

/-!
# Proposition 2.4 by parts with possibly disconnected labels

The integration-by-parts theorem is first applied in the connected
refinement. Its consequence for an arbitrary fixed open set applies to
the original space. In particular it supplies a high value in each
one-branch chart of a finite cover of an original regular tube. The
local ball estimate on these charts gives a bound for the whole tube,
even when different charts belong to different connected components.
No relation between the two systems of radii is needed.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace UniformSkoda.Snc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} {S : Family E X I (n + 1)} {G : S.AmbientMetric}

namespace Family.AmbientMetric.HasPotentials

/-- Proposition 2.4 on the split components supplies a finite high point
on every fixed open set meeting the central fibre. -/
theorem finite_high_in_open_refined (hg : G.HasPotentials) {W : Set X} (ho : IsOpen W)
    (hne : (S.fibre 0 ∩ W).Nonempty) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∃ x ∈ S.fibre t ∩ W, ((u x).toReal : EReal) = u x ∧ ((-H : ℝ) : EReal) ≤ u x :=
  hg.refine.finite_high_in_open S.refine_component_preconnected ho hne

theorem high_in_open_refined (hg : G.HasPotentials) {W : Set X} (ho : IsOpen W)
    (hne : (S.fibre 0 ∩ W).Nonempty) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ∃ x ∈ S.fibre t ∩ W, ((-H : ℝ) : EReal) ≤ u x :=
  hg.refine.high_in_open S.refine_component_preconnected ho hne

/-- The old labelled chart has the same coordinates and local potential
in the refined family. Its centre witnesses the open set condition. -/
theorem abs_regular_chart (hg : G.HasPotentials) (P : S.Polydisc) (hf : P.Framed)
    (hp : P.p = 0) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      (∫⁻ x in S.fibre t ∩ P.small, (u x).abs ∂G.volume t) ≤ L := by
  obtain ⟨A, _, ha⟩ := hg.high_in_open_refined P.isOpen_small
    ⟨P.map 0, P.centre, P.mem_small⟩
  obtain ⟨L, hLf, hb⟩ := G.positiveRegularVolume.regularVolume.abs_of_high P hf hp A
  refine ⟨L, hLf, ?_⟩
  filter_upwards [ha, hb] with t hta htb
  exact fun u hu => htb u hu (hta u hu)

private theorem abs_regular_cover (hg : G.HasPotentials) (s : Finset S.Polydisc)
    (hs : ∀ P ∈ s, P.Framed ∧ P.p = 0) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      (∫⁻ x in S.fibre t ∩ ⋃ P ∈ s, P.small, (u x).abs ∂G.volume t) ≤ L := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, ENNReal.zero_ne_top, by simp⟩
  | @insert P s hP ih =>
    obtain ⟨hf, hp⟩ := hs P (Finset.mem_insert_self _ _)
    obtain ⟨L, hLf, hL⟩ := hg.abs_regular_chart P hf hp
    obtain ⟨M, hMf, hM⟩ := ih fun Q hQ => hs Q (Finset.mem_insert_of_mem hQ)
    refine ⟨L + M, ENNReal.add_ne_top.mpr ⟨hLf, hMf⟩, ?_⟩
    filter_upwards [hL, hM] with t hl hm
    intro u hu
    rw [Finset.set_biUnion_insert, inter_union_distrib_left]
    exact (lintegral_union_le _ _ _).trans (add_le_add (hl u hu) (hm u hu))

variable [Fintype I] {ρ : Finset I → ℝ}

/-- A uniform extended absolute integral bound on every old regular
tube. It uses only that the tube has a finite regular chart cover. -/
theorem abs_original_tube (hg : G.HasPotentials) (hρ : S.AdaptedRadii ρ) (i : I) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      (∫⁻ x in S.fibre t ∩ S.region ρ {i}, (u x).abs ∂G.volume t) ≤ ENNReal.ofReal B := by
  obtain ⟨s, hs, hc⟩ := hρ.2 {i} (S.singleton_mem_strata i)
  obtain ⟨L, hLf, hL⟩ := hg.abs_regular_cover s fun P hp =>
    ⟨(hs P hp).1, P.p_eq_zero_of_singleton (hs P hp).2⟩
  refine ⟨L.toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [hL] with t hl
  intro u hu
  rw [ENNReal.ofReal_toReal hLf]
  exact (lintegral_mono_set (inter_subset_inter_right _ hc)).trans (hl u hu)

end Family.AmbientMetric.HasPotentials

variable [Fintype I] {ρ : Finset I → ℝ}

/-- Equation (3) for a prescribed adapted system. Only the old
singletons need a central point to obtain the supremum estimate. -/
theorem proposition_2_4_of_radii_refined (hg : G.HasPotentials) (hρ : S.AdaptedRadii ρ)
    (hne : ∀ i, (S.fibre 0 ∩ S.region ρ {i}).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      G.IsVolumeAt t (G.volume t) ∧ (G.volume t).support = S.fibre t ∧
      ∀ u, S.Normalized t u → (∀ᵐ x ∂G.volume t, ((u x).toReal : EReal) = u x) ∧
      ∀ i, ((-C : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) ∧
        IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (G.volume t) ∧
        -C ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂G.volume t := by
  choose A _ ha using fun i => hg.high_in_open_refined (S.isOpen_region ρ {i}) (hne i)
  choose B hb hb' using hg.abs_original_tube hρ
  obtain ⟨M, hM⟩ := (finite_range fun i => max (A i) (B i)).bddAbove
  obtain ⟨_, _, hp⟩ := hg.uniform_bound
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventually_all.mpr ha, eventually_all.mpr hb', hp,
    G.eventually_isVolumeAt, G.eventually_support_eq] with t hta htb hfin hμ he
  refine ⟨hμ, he, fun u hu => ⟨(hfin u hu).1, ?_⟩⟩
  intro i
  have hle : max (A i) (B i) ≤ max 1 M :=
    (hM (mem_range_self i)).trans (le_max_right _ _)
  obtain ⟨x, hx, hh⟩ := hta i u hu
  obtain ⟨hi, hl⟩ := (signed_integral_of_abs (hb i)
    ((hu.aemeasurable (G.volume t)).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
    (htb i u hu)).2
  exact ⟨(EReal.coe_le_coe_iff.mpr (neg_le_neg ((le_max_left _ _).trans hle))).trans
    (hh.trans (le_sSup (mem_image_of_mem u hx))), hi,
    (neg_le_neg ((le_max_right _ _).trans hle)).trans hl⟩

/-- For all sufficiently thin old systems, the required central points
exist. This version uses no connectedness assumption on the labels. -/
theorem proposition_2_4_all_radii_refined (hg : G.HasPotentials) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : Finset I → ℝ, S.AdaptedRadii ρ → (∀ J, ρ J ≤ ε) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        G.IsVolumeAt t (G.volume t) ∧ (G.volume t).support = S.fibre t ∧
        ∀ u, S.Normalized t u → (∀ᵐ x ∂G.volume t, ((u x).toReal : EReal) = u x) ∧
        ∀ i, ((-C : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) ∧
          IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (G.volume t) ∧
          -C ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂G.volume t := by
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨ε, hε, he⟩ := (hpos.and S.eventually_central_regions).exists
  refine ⟨ε, hε, fun ρ hρ hs => proposition_2_4_of_radii_refined hg hρ ?_⟩
  exact fun i => he {i} (S.singleton_mem_strata i) ρ fun J => ⟨hρ.1 J, hs J⟩

/-- Proposition 2.4 by integration by parts on the connected refinement,
stated on the tubes and with the volume of the original labelled family. -/
theorem proposition_2_4_by_parts_refined (hg : G.HasPotentials) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Finset I → ℝ, S.AdaptedRadii ρ ∧ (∀ J, 0 < ρ J ∧ ρ J ≤ ε) ∧
      (∀ J ∈ S.strata, (S.fibre 0 ∩ S.region ρ J).Nonempty) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
        G.IsVolumeAt t (G.volume t) ∧ (G.volume t).support = S.fibre t ∧
        ∀ u, S.Normalized t u → (∀ᵐ x ∂G.volume t, ((u x).toReal : EReal) = u x) ∧
        ∀ i, ((-C : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) ∧
          IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (G.volume t) ∧
          -C ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂G.volume t := by
  obtain ⟨ρ, hr, hs, hm⟩ := S.exists_regular_radii hε
  exact ⟨ρ, hr, fun J => ⟨hr.1 J, hs J⟩, hm,
    proposition_2_4_of_radii_refined hg hr fun i => hm {i} (S.singleton_mem_strata i)⟩

end UniformSkoda.Snc
