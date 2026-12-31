module

public import UniformSkoda.Kahler.Zero
import UniformSkoda.Integration.Mixed
import UniformSkoda.Integration.Cutoff
import UniformSkoda.TestFunction.GraphTrace
import PshLines.PshAddition
import PshLines.SmoothPlurisubharmonic

/-!
# Local PSH germs and holomorphic discs in Li §2

One corrected PSH germ in one frame and one set of independent variables
at each point suffices. These germs give upper semicontinuity on the fibre.
The equal Levi forms of two frames make their difference pluriharmonic.
Changing frame on the disc and applying the local submean criterion then
recover all the tests in the normalized class, even at poles.
-/

public section
noncomputable section

open Set Metric Filter PshLines UniformSkoda.TestFunction UniformSkoda.Integration
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Snc.Family

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {V W : Frame X} {t : ℂ} {u : X → EReal} {x : X}

namespace Polydisc

variable (P : S.Polydisc)

/-- Independent coordinates of a point in the adapted chart. -/
@[expose] def fibreCoord (x : X) : LogSpace P.p P.q :=
  independentProjection (P.map.symm x)

theorem coord_of_mem (ht : t ≠ 0) (hx : x ∈ S.fibre t) (hp : x ∈ P.map '' ball 0 1) :
    P.fibreCoord x ∈ independentDomain P.p P.q (t / P.a) ∧ P.param t (P.fibreCoord x) = x := by
  obtain ⟨w, hw, rfl⟩ := hp
  have hc := ball_subset_closedBall hw
  have he : productMap P.a w = t := (P.equation _ hc).symm.trans hx
  rw [fibreCoord, P.map.left_inv (P.source hc), param, Function.comp_apply,
    cartesianFibre_independentProjection he ht]
  exact ⟨⟨fun j => factor_ne_zero (he.trans_ne ht) (some j),
    by rwa [cartesianFibre_independentProjection he ht]⟩, rfl⟩

theorem coord_inverse_near (ht : t ≠ 0) (hp : x ∈ P.map '' ball 0 1) :
    ∀ᶠ y in 𝓝[S.fibre t] x, P.param t (P.fibreCoord y) = y := by
  have ho := P.map.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans P.source)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ho.eventually_mem hp)] with y hy hm
  exact (P.coord_of_mem ht hy hm).2

theorem analyticAt_fibreCoord (hp : x ∈ P.map '' ball 0 1) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, LogSpace P.p P.q) ω P.fibreCoord x := by
  obtain ⟨w, hw, rfl⟩ := hp
  exact (analyticAt_independentProjection _).contDiffAt.contMDiffAt.comp _
    (P.inverse _ (ball_subset_closedBall hw))

end Polydisc

/-- At each point choose a single frame and a chart through it. Only
the germ of the corrected potential in the independent variables is
tested. No upper semicontinuity or disc inequalities are assumed. -/
@[expose] def LocalPsh (S : Family E X I d) (t : ℂ) (u : X → EReal) : Prop :=
  ∀ x ∈ S.fibre t, ∃ (P : S.Polydisc) (V : Frame X), V ∈ S.frames ∧
    x ∈ V.domain ∧ x ∈ P.map '' ball 0 1 ∧
    PlurisubharmonicAt (fun z => u (P.param t z) +
      ((V.pot (P.param t z) / logLength t : ℝ) : EReal)) (P.fibreCoord x)

theorem LocalPsh.upperSemicontinuousOn (hu : S.LocalPsh t u) (ht : t ≠ 0) :
    UpperSemicontinuousOn u (S.fibre t) := by
  intro x hx
  obtain ⟨P, V, _, hv, hp, hg⟩ := hu x hx
  have hc := hg.upperSemicontinuousAt.comp (P.analyticAt_fibreCoord hp).continuousAt
  have hn : ContinuousAt (fun y => ((-(V.pot y / logLength t) : ℝ) : EReal)) x :=
    continuous_coe_real_ereal.continuousAt.comp
      ((V.continuous.continuousAt (V.isOpen.mem_nhds hv)).div_const _).neg
  apply ((hc.upperSemicontinuousWithinAt _).add'
    (hn.upperSemicontinuousAt.upperSemicontinuousWithinAt _) (EReal.continuousAt_add
      (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))).congr_of_eventuallyEq hx
  filter_upwards [P.coord_inverse_near ht hp] with y he
  simp only [Function.comp_apply, he, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero,
    add_zero]

/-- Any real multiple of a change of frame is PSH on the overlap.
Using both signs recovers pluriharmonicity. -/
theorem KahlerPotentials.pshOn_frameChange (h : S.KahlerPotentials) (P : S.Polydisc)
    (hw : W ∈ S.frames) (hv : V ∈ S.frames) (a : ℝ) :
    PlurisubharmonicOn (fun z => ((a * (W.pot (P.map z) - V.pot (P.map z)) : ℝ) : EReal))
      (ball 0 1 ∩ P.map ⁻¹' (W.domain ∩ V.domain)) := by
  let U := ball 0 1 ∩ P.map ⁻¹' (W.domain ∩ V.domain)
  have ho : IsOpen U :=
    (P.map.continuousOn.mono (ball_subset_closedBall.trans P.source)).isOpen_inter_preimage
      isOpen_ball (W.isOpen.inter V.isOpen)
  let φ := (W.pot ∘ P.map) + -(V.pot ∘ P.map)
  have hd₁ (z) (hz : z ∈ U) : ContDiffAt ℝ 2 (W.pot ∘ P.map) z :=
    (h.smooth P W hw z (ball_subset_closedBall hz.1) hz.2.1).of_le (by simp)
  have hd₂ (z) (hz : z ∈ U) : ContDiffAt ℝ 2 (V.pot ∘ P.map) z :=
    (h.smooth P V hv z (ball_subset_closedBall hz.1) hz.2.2).of_le (by simp)
  have hd (z) (hz : z ∈ U) : ContDiffAt ℝ 2 φ z := (hd₁ z hz).add (hd₂ z hz).neg
  have hs : ContDiffOn ℝ 2 (a • φ) U := fun z hz => ((hd z hz).const_smul a).contDiffWithinAt
  intro z hz
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  obtain ⟨g, hg, he⟩ := extend_smooth_near (n := 2) (isCompact_closedBall z r) ho hr' hs
  have hp : PlurisubharmonicOn (fun w => (g w : EReal)) (ball z r) := by
    apply plurisubharmonicOn_of_levi_nonneg hg isOpen_ball
    intro y hy v
    have hy' := hr' (ball_subset_closedBall hy)
    have hc := levi_congr (he y (ball_subset_closedBall hy)) v
    have heq := h.agree P W V hw hv y (ball_subset_closedBall hy'.1) hy'.2.1 hy'.2.2 v
    rw [levi_eq_four_mul, levi_eq_four_mul] at heq
    have hn : ContDiffAt ℝ 2 (-(V.pot ∘ P.map)) y := (hd₂ y hy').neg
    rw [levi_eq_four_mul, levi_eq_four_mul, leviForm_smul (hd y hy')] at hc
    dsimp only [φ] at hc
    rw [leviForm_add (hd₁ y hy') hn, leviForm_neg, mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) heq,
      add_neg_cancel, mul_zero, mul_zero] at hc
    linarith
  apply (hp z (mem_ball_self hr)).congr
  filter_upwards [he z (mem_closedBall_self hr.le)] with y hy
  rw [hy]
  simp only [φ, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, Function.comp_apply,
    sub_eq_add_neg]

/-- Pull back the local germ to the given disc and add the PSH change
of frame. The choice of initial chart and frame can vary along the disc. -/
theorem LocalPsh.pshOn_disc (hu : S.LocalPsh t u) (h : S.KahlerPotentials) (ht : t ≠ 0)
    (hw : W ∈ S.frames) {Ω : Set ℂ} (ho : IsOpen Ω) {f : ℂ → X}
    (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ω f Ω) (hm : MapsTo f Ω (S.fibre t ∩ W.domain)) :
    PlurisubharmonicOn (fun z => u (f z) + ((W.pot (f z) / logLength t : ℝ) : EReal)) Ω := by
  intro z hz
  obtain ⟨P, V, hv, hx, hp, hg⟩ := hu _ (hm hz).1
  have hfz := hf.contMDiffAt (ho.mem_nhds hz)
  have hc : AnalyticAt ℂ (P.fibreCoord ∘ f) z :=
    (contMDiffAt_iff_contDiffAt.mp ((P.analyticAt_fibreCoord hp).comp z hfz)).analyticAt
  have h₁ := pshAt_comp (f := P.fibreCoord ∘ f) hg hc
  have hi : AnalyticAt ℂ (P.map.symm ∘ f) z := by
    obtain ⟨w, hw, he⟩ := hp
    have hi := P.inverse w (ball_subset_closedBall hw)
    rw [he] at hi
    exact (contMDiffAt_iff_contDiffAt.mp (hi.comp z hfz)).analyticAt
  have h₂ := h.pshOn_frameChange P hw hv (logLength t)⁻¹
  have hs : (P.map.symm ∘ f) z ∈ ball 0 1 ∩ P.map ⁻¹' (W.domain ∩ V.domain) := by
    obtain ⟨w, hw, he⟩ := hp
    rw [Function.comp_apply, ← he, P.map.left_inv (P.source (ball_subset_closedBall hw))]
    exact ⟨hw, show P.map w ∈ W.domain ∩ V.domain by rw [he]; exact ⟨(hm hz).2, hx⟩⟩
  have h₃ := pshAt_comp (h₂ _ hs) hi
  have hft : Tendsto f (𝓝 z) (𝓝[S.fibre t] (f z)) := tendsto_nhdsWithin_iff.mpr
    ⟨hfz.continuousAt, (ho.eventually_mem hz).mono fun _ hy => (hm hy).1⟩
  have htgt : f z ∈ P.map.target := by
    obtain ⟨w, hw, he⟩ := hp
    rw [← he]
    exact P.map.map_source (P.source (ball_subset_closedBall hw))
  apply (h₁.add h₃).congr
  filter_upwards [hft.eventually (P.coord_inverse_near ht hp),
    hfz.continuousAt.eventually (P.map.open_target.eventually_mem htgt)] with y hy hy'
  simp only [Function.comp_apply, hy, P.map.right_inv hy', add_assoc, ← EReal.coe_add,
    inv_mul_eq_div, sub_div, add_sub_cancel]

theorem LocalPsh.normalized (hu : S.LocalPsh t u) (h : S.KahlerPotentials) (ht : t ≠ 0)
    (hs : sSup (u '' S.fibre t) = 0) : S.Normalized t u := by
  refine ⟨hu.upperSemicontinuousOn ht, hs, ?_⟩
  intro W hw Ω ho f hf hm
  exact circleSubmeanOn_of_psh (hu.pshOn_disc h ht hw ho hf hm)

/-- On small nonzero fibres the atlas of the model covers every
point. A PSH germ at each point therefore follows from the logarithmic
tests without needing any change of frame. -/
theorem eventually_localPsh_of_model (S : Family E X I d) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u : X → EReal, S.model.Normalized t u → S.LocalPsh t u := by
  obtain ⟨s, hs, hcover⟩ := S.model.finite_cover
  filter_upwards [self_mem_nhdsWithin, hcover] with t ht hcov
  intro u hu x hx
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcov hx)
  have hp := image_mono (f := c.map) c.coreDomain_subset hxc
  obtain ⟨P, V, hv, hm, rfl⟩ := hs c hc
  have hxV : x ∈ V.domain := by
    obtain ⟨w, hw, rfl⟩ := hp
    exact hm (ball_subset_closedBall hw)
  refine ⟨P, V, hv, hxV, hp, ?_⟩
  have h := (Model.normalized_iff_coordinate_psh ht).mp hu
  exact h.2.2 _ (P.mem_atlas hv hm) _ (P.coord_of_mem ht hx hp).1

theorem KahlerPotentials.eventually_normalized_iff_model (h : S.KahlerPotentials) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u : X → EReal, S.Normalized t u ↔ S.model.Normalized t u := by
  filter_upwards [self_mem_nhdsWithin, S.eventually_localPsh_of_model] with t ht hd
  exact fun u => ⟨fun hu => hu.model ht, fun hu => (hd u hu).normalized h ht hu.2.1⟩

theorem KahlerPotentials.eventually_normalized_iff_localPsh (h : S.KahlerPotentials) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u : X → EReal, S.Normalized t u ↔
      sSup (u '' S.fibre t) = 0 ∧ S.LocalPsh t u := by
  filter_upwards [self_mem_nhdsWithin, S.eventually_localPsh_of_model] with t ht hd
  exact fun u => ⟨fun hu => ⟨hu.2.1, hd u (hu.model ht)⟩, fun hv => hv.2.normalized h ht hv.1⟩

theorem LocalPsh.congr {v : X → EReal} (hu : S.LocalPsh t u) (ht : t ≠ 0)
    (he : EqOn u v (S.fibre t)) : S.LocalPsh t v := by
  intro x hx
  obtain ⟨P, V, hv, hxV, hp, hg⟩ := hu x hx
  refine ⟨P, V, hv, hxV, hp, hg.congr ?_⟩
  filter_upwards [(isOpen_independentDomain _ _ _).eventually_mem
    (P.coord_of_mem ht hx hp).1] with z hz
  rw [he (P.param_mem t hz)]

/-- The corrected local PSH test on the fibre itself. Extending by
zero just provides a total function to evaluate the coordinate germ.
The result is independent of the extension. -/
@[expose] def FibreLocalPsh (S : Family E X I d) (t : ℂ) (u : S.fibre t → EReal) : Prop :=
  S.LocalPsh t (Function.extend Subtype.val u (fun _ => 0))

theorem fibreLocalPsh_iff (ht : t ≠ 0) :
    S.FibreLocalPsh t (u ∘ Subtype.val) ↔ S.LocalPsh t u := by
  have he : EqOn (Function.extend Subtype.val (u ∘ (Subtype.val : S.fibre t → X))
      (fun _ => 0)) u (S.fibre t) := by
    intro x hx
    exact congrFun (Function.extend_comp Subtype.val_injective _ _) (⟨x, hx⟩ : S.fibre t)
  exact ⟨fun hu => LocalPsh.congr hu ht he, fun hu => hu.congr ht he.symm⟩

/-- The normalized potentials in Theorem 2.9 can be tested by a single
corrected PSH germ through each point. Even upper semicontinuity on
the fibre follows from these tests. -/
theorem KahlerPotentials.eventually_fibreNormalized_iff_localPsh (h : S.KahlerPotentials) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u : S.fibre t → EReal, S.FibreNormalized t u ↔
      sSup (range u) = 0 ∧ S.FibreLocalPsh t u := by
  filter_upwards [h.eventually_normalized_iff_localPsh] with t hd
  intro u
  let v : X → EReal := Function.extend Subtype.val u (fun _ => 0)
  have he : v ∘ Subtype.val = u := Function.extend_comp Subtype.val_injective _ _
  have hf : S.FibreNormalized t u ↔ S.Normalized t v := by
    rw [← fibreNormalized_iff, he]
  have hr : range u = v '' S.fibre t := by rw [← he, range_comp, Subtype.range_val]
  rw [hf, hd v, hr]
  rfl

end UniformSkoda.Snc.Family
