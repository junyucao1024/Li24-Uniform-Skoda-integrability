module

public import UniformSkoda.Integration.BallChainRegular
public import UniformSkoda.Integration.BallChainLocal
public import UniformSkoda.Snc.Regular

/-!
# From a high point on a regular tube to a uniform integral bound

Li §2.3, Lemma 2.3 and the first sentence of the proof of Proposition 2.4.
The finite cover of the tube has fixed one-branch charts. Starting in
one of them, extend the high-point estimate to every such chart using
preconnectedness of the smooth central part. Each overlap step uses
only a ball submean estimate, so there is no need for a quantitative
bound on the necks connecting distinct components.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d} {i : I}

/-- Within one connected component the propagation constants and the
parameter neighbourhood can be chosen before the potential. The chain
may leave the prescribed tube and use other one-branch charts. -/
theorem Polydisc.high_on_component (P Q : S.Polydisc)
    (hconn : IsPreconnected (S.component i)) (hP : P.Framed) (hlP : P.labels = {i})
    (hQ : Q.Framed) (hlQ : Q.labels = {i}) (A : ℝ) :
    ∃ B : ℝ, ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      P.High t u A → Q.High t u B := by
  let good (R : S.Polydisc) : Prop :=
    ∃ B : ℝ, ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      P.High t u A → R.High t u B
  let W (F : S.Polydisc → Prop) :=
    ⋃ (R : S.Polydisc) (_ : R.Framed ∧ R.labels = {i} ∧ F R), R.small
  have ho (F) : IsOpen (W F) := isOpen_iUnion fun R => isOpen_iUnion fun _ => R.isOpen_small
  let bad := fun R => ¬ good R
  have hcov : S.component i ∩ S.model.regular ⊆ W good ∪ W bad := by
    intro x hx
    obtain ⟨R, hf, hl, hxr⟩ := exists_regular_part_chart hx
    by_cases hg : good R
    · exact Or.inl (mem_iUnion₂.mpr ⟨R, ⟨hf, hl, hg⟩, hxr⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨R, ⟨hf, hl, hg⟩, hxr⟩)
  have hgP : good P := ⟨A, Eventually.of_forall fun _ _ _ h => h⟩
  change good Q
  by_contra hbad
  obtain ⟨x, hx, hu, hv⟩ := isPreconnected_regular_part hconn _ _ (ho good) (ho bad) hcov
    ⟨_, P.centre_mem_regular_part hlP, mem_iUnion₂.mpr ⟨P, ⟨hP, hlP, hgP⟩, P.mem_small⟩⟩
    ⟨_, Q.centre_mem_regular_part hlQ, mem_iUnion₂.mpr ⟨Q, ⟨hQ, hlQ, hbad⟩, Q.mem_small⟩⟩
  obtain ⟨R, ⟨hf, hl, C, hC⟩, hxr⟩ := mem_iUnion₂.mp hu
  obtain ⟨T, ⟨_, _, hT⟩, hxt⟩ := mem_iUnion₂.mp hv
  obtain ⟨D, hD⟩ := R.high_on_overlap hf (R.p_eq_zero_of_singleton hl) C T
    ⟨x, ⟨S.vertical i hx.1, hxr⟩, hxt⟩
  refine hT ⟨D, ?_⟩
  filter_upwards [hC, hD] with t hc hd
  exact fun u hu hh => hd u hu (hc u hu hh)

variable [MeasurableSpace X] [BorelSpace X] {μ : ℂ → Measure X}

/-- For a fixed initial chart, sum the absolute integral estimates over
an arbitrary finite family of destination charts. -/
private theorem abs_from_seed (hμ : S.RegularVolume μ)
    (hconn : IsPreconnected (S.component i)) (A : ℝ)
    (P : S.Polydisc) (hP : P.Framed) (hlP : P.labels = {i})
    (s : Finset S.Polydisc) (hs : ∀ Q ∈ s, Q.Framed ∧ Q.labels = {i}) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      P.High t u A → (∫⁻ x in S.fibre t ∩ ⋃ Q ∈ s, Q.small, (u x).abs ∂μ t) ≤ L := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, ENNReal.zero_ne_top, by simp⟩
  | @insert Q s hqs ih =>
    obtain ⟨hQ, hlQ⟩ := hs Q (Finset.mem_insert_self _ _)
    obtain ⟨B, hB⟩ := P.high_on_component Q hconn hP hlP hQ hlQ A
    obtain ⟨L, hLf, hL⟩ := hμ.abs_of_high Q hQ (Q.p_eq_zero_of_singleton hlQ) B
    obtain ⟨M, hMf, hM⟩ := ih fun R hr => hs R (Finset.mem_insert_of_mem hr)
    refine ⟨L + M, ENNReal.add_ne_top.mpr ⟨hLf, hMf⟩, ?_⟩
    filter_upwards [hB, hL, hM] with t hb hl hm
    intro u hu hh
    rw [Finset.set_biUnion_insert, inter_union_distrib_left]
    exact (lintegral_union_le _ _ _).trans
      (add_le_add (hl u hu (hb u hu hh)) (hm u hu hh))

variable [Fintype I] {ρ : Finset I → ℝ}

/-- The upper bound for the extended absolute integral is uniform over
all possible starting points of the high-value estimate. -/
theorem RegularVolume.ballChain_abs (hμ : S.RegularVolume μ) (hρ : S.AdaptedRadii ρ)
    (hconn : IsPreconnected (S.component i)) (A : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ((-A : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) →
      (∫⁻ x in S.fibre t ∩ S.region ρ {i}, (u x).abs ∂μ t) ≤ ENNReal.ofReal B := by
  classical
  obtain ⟨s, hs, hcov⟩ := hρ.2 {i} (S.singleton_mem_strata i)
  choose! L hLf hL using fun P hP =>
    abs_from_seed hμ hconn (A + 1) P (hs P hP).1 (hs P hP).2 s hs
  let M := ∑ P ∈ s, L P
  have hMf : M ≠ ⊤ := (ENNReal.sum_lt_top.mpr (fun P hP => lt_top_iff_ne_top.mpr (hLf P hP))).ne
  refine ⟨M.toReal + 1, by positivity, ?_⟩
  filter_upwards [(eventually_all_finset s).mpr hL] with t ht
  intro u hu hsup
  have hlt : ((-(A + 1) : ℝ) : EReal) < sSup (u '' (S.fibre t ∩ S.region ρ {i})) :=
    (EReal.coe_lt_coe_iff.mpr (by linarith : -(A + 1) < -A)).trans_le hsup
  obtain ⟨_, ⟨x, ⟨hx, hr⟩, rfl⟩, hv⟩ := lt_sSup_iff.mp hlt
  obtain ⟨P, hp, hxp⟩ := mem_iUnion₂.mp (hcov hr)
  have hi := ht P hp u hu ⟨x, ⟨hx, hxp⟩, hv.le⟩
  have hM : L P ≤ M := Finset.single_le_sum (fun _ _ => bot_le) hp
  refine (lintegral_mono_set (inter_subset_inter_right _ hcov)).trans
    (hi.trans (hM.trans ?_))
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hMf]
  exact le_add_of_nonneg_right bot_le

/-- Li §2.3. A lower bound for the supremum on the regular tube of
one connected component gives a signed integral bound on that tube.
The constants do not depend on the potential or the small parameter. -/
theorem RegularVolume.ballChain_l1 (hμ : S.RegularVolume μ) (hρ : S.AdaptedRadii ρ)
    (hconn : IsPreconnected (S.component i)) (A : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      ((-A : ℝ) : EReal) ≤ sSup (u '' (S.fibre t ∩ S.region ρ {i})) →
      IntegrableOn (fun x => (u x).toReal) (S.fibre t ∩ S.region ρ {i}) (μ t) ∧
        -B ≤ ∫ x in S.fibre t ∩ S.region ρ {i}, (u x).toReal ∂μ t := by
  obtain ⟨B, hB, he⟩ := hμ.ballChain_abs hρ hconn A
  refine ⟨B, hB, ?_⟩
  filter_upwards [he] with t ht
  intro u hu hs
  exact (signed_integral_of_abs hB.le ((hu.aemeasurable (μ t)).mono_measure
    (Measure.restrict_mono inter_subset_left le_rfl)) (ht u hu hs)).2

end UniformSkoda.Snc.Family
