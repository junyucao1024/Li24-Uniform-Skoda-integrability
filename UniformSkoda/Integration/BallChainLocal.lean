module

public import UniformSkoda.TestFunction.VolumeRegular
public import UniformSkoda.LocalL1

/-!
# A uniform integral bound on one regular chart and transfer on overlaps

Li §2.3, Lemma 2.3 and Proposition 2.4. For a one-branch chart the
independent coordinates fill the same unit ball for all small parameters.
We use the ball submean bound there with a moving initial point. A fixed
ball inside a central overlap persists in all sufficiently close fibres,
so one can select a new point with a controlled value.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory PshLines
open scoped Topology ENNReal

namespace UniformSkoda.Snc.Family

section Local

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

private theorem corrected_abs {c P : ℝ} (hc : |c| ≤ P) (v : EReal) :
    v.abs ≤ (v + (c : EReal)).abs + ENNReal.ofReal P := by
  induction v with
  | bot => simp
  | top => simp
  | coe x =>
    rw [← EReal.coe_add, EReal.abs_def, EReal.abs_def,
      ← ENNReal.ofReal_add (abs_nonneg _) ((abs_nonneg _).trans hc)]
    exact ENNReal.ofReal_le_ofReal
      ((show |x| ≤ |x + c| + |c| by simpa using abs_sub (x + c) c).trans
        (add_le_add_right hc _))

/-- The ball-chain bound on a fixed half-ball allows a bounded
potential correction. This uses no exponential-integrability estimate. -/
private theorem uniform_half_ball (μ : Measure F) [μ.IsAddHaarMeasure]
    {P : ℝ} (hP : 0 ≤ P) (A : ℝ) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (v : F → EReal) (b : F → ℝ),
      PlurisubharmonicOn (fun z => v z + (b z : EReal)) (ball 0 1) →
      (∀ z ∈ ball (0 : F) 1, v z ≤ 0 ∧ |b z| ≤ P) →
      (∃ z ∈ closedBall (0 : F) (1 / 2), ((-A : ℝ) : EReal) ≤ v z) →
      (∫⁻ z in closedBall (0 : F) (1 / 2), (v z).abs ∂μ) ≤ L := by
  let K := closedBall (0 : F) (1 / 2)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hsub : K ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  obtain ⟨L, hLf, hL⟩ := psh_uniform_l1 μ isOpen_ball isPreconnected_ball
    hk hsub hk hsub hP (A + P)
  refine ⟨L + ENNReal.ofReal P * μ K,
    ENNReal.add_ne_top.mpr ⟨hLf, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.measure_lt_top.ne⟩,
    ?_⟩
  rintro v b hv hu ⟨z, hz, hzv⟩
  let w := fun y => v y + (b y : EReal)
  have hup : ∀ y ∈ ball (0 : F) 1, w y ≤ (P : EReal) := by
    intro y hy
    simpa only [zero_add] using add_le_add (hu y hy).1
      (EReal.coe_le_coe_iff.mpr (abs_le.mp (hu y hy).2).2)
  have hw : ((-(A + P) : ℝ) : EReal) ≤ w z := by
    rw [neg_add, EReal.coe_add]
    exact add_le_add hzv (EReal.coe_le_coe_iff.mpr (abs_le.mp (hu z (hsub hz)).2).1)
  calc
    _ ≤ ∫⁻ y in K, ((w y).abs + ENNReal.ofReal P) ∂μ :=
      setLIntegral_mono' hk.measurableSet fun y hy => corrected_abs (hu y (hsub hy)).2 _
    _ = (∫⁻ y in K, (w y).abs ∂μ) + ENNReal.ofReal P * μ K := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := add_le_add (hL w hv hup ⟨z, hz, hw⟩) le_rfl

end Local

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}

namespace Polydisc

variable (P : S.Polydisc)

/-- The initial point may be anywhere in the smaller graph chart. -/
@[expose] def High (t : ℂ) (u : X → EReal) (A : ℝ) : Prop :=
  ∃ x ∈ S.fibre t ∩ P.small, ((-A : ℝ) : EReal) ≤ u x

private theorem regularDomain_half (hp : P.p = 0) (t : ℂ) :
    P.regularDomain t ⊆ closedBall 0 (1 / 2) := by
  let : IsEmpty (Fin P.p) := by rw [hp]; infer_instance
  intro z hz
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  refine ⟨by rw [Subsingleton.elim z.1 0, norm_zero]; norm_num, ?_⟩
  exact (norm_snd_le (cartesianFibre (t / P.a) z)).trans (le_of_lt hz)

private theorem eventually_unit_ball (hp : P.p = 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ball 0 1 ⊆ independentDomain P.p P.q (t / P.a) := by
  let : IsEmpty (Fin P.p) := by rw [hp]; infer_instance
  have he : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t / P.a‖ < 1 :=
    (show ContinuousAt (fun t : ℂ => ‖t / P.a‖) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  intro z hz
  refine ⟨fun j => isEmptyElim j, ?_⟩
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff zero_lt_one]
  refine ⟨?_, (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)⟩
  rintro (_ | j)
  · simpa [cartesianFibre, Fintype.prod_empty] using ht
  · exact isEmptyElim j

/-- The integral is an extended nonnegative integral so a pole of the
original potential is never silently counted as zero. -/
theorem coordinate_l1_of_high (hf : P.Framed) (hp : P.p = 0) (A : ℝ) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ u, S.Normalized t u → P.High t u A →
        (∫⁻ y in P.regularDomain t, (u (P.param t y)).abs) ≤ L := by
  let := logSpace_haar P.p P.q
  obtain ⟨V, hV, hm⟩ := hf
  obtain ⟨C, hC, hb⟩ := (P.toChart V hm).exists_potential_bound
  obtain ⟨L, hLf, hL⟩ := uniform_half_ball (volume : Measure (LogSpace P.p P.q)) hC A
  refine ⟨L, hLf, ?_⟩
  filter_upwards [P.eventually_unit_ball hp, self_mem_nhdsWithin,
    tendsto_logLength.eventually (eventually_ge_atTop 1)] with t hball ht hlen
  rintro u hu ⟨x, hx, hxu⟩
  rw [← P.image_regularDomain hp ht] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hpsh := HolomorphicDiscPshOn.psh (P.coordinatePsh hV hm hu)
    (isOpen_independentDomain _ _ _)
  refine (lintegral_mono_set (P.regularDomain_half hp t)).trans
    (hL (u ∘ P.param t) (fun y => V.pot (P.param t y) / logLength t)
      (hpsh.mono hball) ?_ ⟨z, P.regularDomain_half hp t hz, hxu⟩)
  intro y hy
  have hpos : 0 < logLength t := zero_lt_one.trans_le hlen
  refine ⟨(hu.model ht).nonpos (P.param_mem t (hball hy)), ?_⟩
  rw [abs_div, abs_of_pos hpos]
  exact (div_le_self (abs_nonneg _) hlen).trans
    (hb _ (ball_subset_closedBall (hball hy).2))

/-- A given central overlap contains the image of a *fixed* ball of
independent variables for all sufficiently small nonzero parameters. -/
theorem overlap_ball (hp : P.p = 0) {W : Set X} (ho : IsOpen W)
    (hne : (S.fibre 0 ∩ P.small ∩ W).Nonempty) :
    ∃ (z : LogSpace P.p P.q) (r : ℝ), 0 < r ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ball z r ⊆ P.regularDomain t ∧ MapsTo (P.param t) (ball z r) (S.fibre t ∩ W) := by
  let : IsEmpty (Fin P.p) := by rw [hp]; infer_instance
  obtain ⟨x, ⟨hx, w, hw, rfl⟩, hW⟩ := hne
  have hw' : w ∈ ball 0 1 := ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1) hw
  have hw0 : w.1 none = 0 := by
    change S.π (P.map w) = 0 at hx
    rw [P.equation _ (ball_subset_closedBall hw'), Fintype.prod_option, Fintype.prod_empty,
      mul_one] at hx
    exact (mul_eq_zero.mp hx).resolve_left P.a_ne
  have hc := (P.analytic w (ball_subset_closedBall hw')).continuousAt
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hw) (hc.preimage_mem_nhds (ho.mem_nhds hW)))
  let z : LogSpace P.p P.q := (0, w.2)
  have he : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t / P.a‖ < r :=
    (show ContinuousAt (fun t : ℂ => ‖t / P.a‖) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hr)
  refine ⟨z, r, hr, ?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  have hmap (y : LogSpace P.p P.q) (hy : y ∈ ball z r) :
      cartesianFibre (t / P.a) y ∈ ball w r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hr]
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hy
    refine ⟨?_, hy.2⟩
    rintro (_ | j)
    · simpa [cartesianFibre, Fintype.prod_empty, hw0] using ht
    · exact isEmptyElim j
  have hsub : ball z r ⊆ P.regularDomain t := fun y hy =>
    mem_ball_zero_iff.mp (hs (hmap y hy)).1
  exact ⟨hsub, fun y hy => ⟨(P.regularDomain_param hp t (hsub hy)).1, (hs (hmap y hy)).2⟩⟩

/-- Transfer a high point from one chart to the next by averaging over
a fixed ball in the overlap. The constant may depend on the charts. -/
theorem high_on_overlap (hf : P.Framed) (hp : P.p = 0) (A : ℝ) (Q : S.Polydisc)
    (hne : (S.fibre 0 ∩ P.small ∩ Q.small).Nonempty) :
    ∃ B : ℝ, ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      P.High t u A → Q.High t u B := by
  let := logSpace_haar P.p P.q
  let μ : Measure (LogSpace P.p P.q) := volume
  obtain ⟨L, hLf, hL⟩ := P.coordinate_l1_of_high hf hp A
  obtain ⟨z, r, hr, hball⟩ := P.overlap_ball hp Q.isOpen_small hne
  refine ⟨(L.toReal + 1) / μ.real (ball 0 r), ?_⟩
  filter_upwards [hL, hball] with t hlt hb
  intro u hu hh
  have hi : (∫⁻ y in ball z r, (u (P.param t y)).abs ∂μ) ≤ L :=
    (lintegral_mono_set hb.1).trans (hlt u hu hh)
  obtain ⟨y, hy, _, _, h, _⟩ := Skoda.exists_good_center_on_ball μ z hr hLf hi
  exact ⟨_, hb.2 hy, h.le⟩

end Polydisc

variable [MeasurableSpace X] [BorelSpace X] {μ : ℂ → Measure X}

/-- Move the coordinate bound to the background volume. This direction
of comparison needs only an upper bound for the regular volume density. -/
theorem RegularVolume.abs_of_high (hμ : S.RegularVolume μ) (P : S.Polydisc)
    (hf : P.Framed) (hp : P.p = 0) (A : ℝ) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
      P.High t u A → (∫⁻ x in S.fibre t ∩ P.small, (u x).abs ∂μ t) ≤ L := by
  obtain ⟨L, hLf, hL⟩ := P.coordinate_l1_of_high hf hp A
  obtain ⟨g, hg, _, he⟩ := hμ P hf hp
  obtain ⟨C, _, hC⟩ := P.regularMeasure_bound hp hg
  refine ⟨ENNReal.ofReal C * L, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLf, ?_⟩
  filter_upwards [hL, he] with t hlt het
  intro u hu hh
  have ha : AEMeasurable (fun x => (u x).abs) ((μ t).restrict (S.fibre t ∩ P.small)) :=
    (measurable_ereal_abs.comp_aemeasurable (hu.aemeasurable (μ t))).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
  rw [het] at ha ⊢
  exact (hC t _ ha).trans (mul_le_mul_right (hlt u hu hh) _)

end UniformSkoda.Snc.Family
