module

public import UniformSkoda.RegularPoint
public import UniformSkoda.Strata
import UniformSkoda.LocalMove

/-!
# Propagation along the open regular stratum

Li, §2.3 (Proposition 2.4). In a centred chart at a regular point there
are no independent logarithms. One ball on the fibre contains a smaller
ball above each sufficiently close regular point. The deficit inequality
for corrected potentials transfers a lower bound with loss of order
`1 / logLength t` to that smaller ball. The two radii are fixed before
choosing the nearby fibre. Openness and closedness then give propagation
along any preconnected part of the regular stratum.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory PshLines
open scoped Topology

namespace UniformSkoda

/-- The submean transfer with a bounded correction, at scale `1/L`.
The two constants `C` and `D` can have either sign. -/
private theorem scaled_move {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {x y : E} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsub : ball y s ⊆ ball x r)
    {v : E → EReal} {φ : E → ℝ} {B L C D P : ℝ} (hL : 0 < L)
    (hv : PlurisubharmonicOn (fun z => v z + ((φ z / L : ℝ) : EReal)) (ball x r))
    (hφ : ∀ z ∈ ball x r, |φ z| ≤ P)
    (hup : ∀ z ∈ ball x r, v z ≤ ((B + C / L : ℝ) : EReal))
    (hlo : ((B - D / L : ℝ) : EReal) ≤ v x) :
    ∃ z ∈ ball y s, ((B - ((μ.real (ball 0 r) / μ.real (ball 0 s) + 1) *
      (C + D + 2 * P) - C) / L : ℝ) : EReal) ≤ v z := by
  let f := fun z => v z + ((φ z / L : ℝ) : EReal)
  have hu (z : E) (hz : z ∈ ball x r) : f z ≤ ((B + (C + P) / L : ℝ) : EReal) := by
    rw [add_div, ← add_assoc, EReal.coe_add]
    exact add_le_add (hup z hz) (EReal.coe_le_coe_iff.mpr
      (div_le_div_of_nonneg_right (abs_le.mp (hφ z hz)).2 hL.le))
  have hx : ((B - (D + P) / L : ℝ) : EReal) ≤ f x := by
    rw [add_div, ← sub_sub, sub_eq_add_neg (B - _), ← neg_div, EReal.coe_add]
    exact add_le_add hlo (EReal.coe_le_coe_iff.mpr
      (div_le_div_of_nonneg_right (abs_le.mp (hφ x (mem_ball_self hr))).1 hL.le))
  obtain ⟨z, hz, he⟩ := psh_move μ hr hs hsub hv hu hx
  refine ⟨z, hz, ?_⟩
  have hP := EReal.coe_le_coe_iff.mpr
    (div_le_div_of_nonneg_right (abs_le.mp (hφ z (hsub hz))).2 hL.le)
  have h := EReal.sub_le_sub he hP
  rw [EReal.add_sub_cancel_right, ← EReal.coe_sub] at h
  exact le_trans (EReal.coe_le_coe_iff.mpr (le_of_eq (by ring))) h

variable {p q : ℕ}

/-- With no independent divisorial coordinates, the first factor of
the logarithmic chart is a singleton. -/
private theorem regular_ball [IsEmpty (Fin p)] {w : Ambient p q} {z : LogSpace p q}
    {r : ℝ} (hr : 0 < r) (hw : w ∈ ball 0 r) (he : z.2 = w.2) :
    z ∈ ball 0 r := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hw ⊢
  exact ⟨by rw [Subsingleton.elim z.1 (0 : LogSpace p q).1, dist_self]; exact hr,
    he.symm ▸ hw.2⟩

private theorem regular_logParam_mem [IsEmpty (Fin p)] {w : Ambient p q}
    (hw : ∀ i, w.1 i = 0) {r : ℝ} (hr : 0 < r) {s : ℂ} (hs : ‖s‖ < r)
    {z : LogSpace p q} (hz : z ∈ ball (0, w.2) r) : logParam s z ∈ ball w r := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hr]
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hz
  refine ⟨fun i => ?_, hz.2⟩
  rw [Subsingleton.elim i none, hw, dist_zero_right]
  simpa only [logParam, Option.elim_none, Finset.sum_of_isEmpty, Complex.exp_zero, mul_one] using hs

private theorem regular_tube [IsEmpty (Fin p)] {r T : ℝ} (hr : r ≤ 1) (hT : 0 < T) :
    ball 0 r ⊆ tube p q T := by
  intro z hz
  rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hz
  refine ⟨fun i => ?_, hz.2.trans_le hr⟩
  rw [Subsingleton.elim i none, depth_none, Finset.sum_of_isEmpty, sub_zero]
  exact hT

namespace Model

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {M : Model X}
    {l : Filter ι} {t : ι → ℂ} {u : ι → X → EReal} {b : ι → ℝ}

/-- One local step of the Harnack argument. The upper bound is required
only near the starting point. The target neighbourhood is arbitrary. -/
theorem GoodAt.eventually_regular (ht : Tendsto t l (𝓝[≠] (0 : ℂ)))
    (hu : ∀ᶠ n in l, M.Normalized (t n) (u n)) {x : X} (hx : x ∈ M.regular)
    (hub : M.UpperAt l t u b x) (h : M.GoodAt l t u b x) :
    ∀ᶠ y in 𝓝 x, y ∈ M.regular → M.GoodAt l t u b y := by
  obtain ⟨c, hc, rfl, hp⟩ := M.regular_chart hx
  let : IsEmpty (Fin c.p) := by rw [hp]; infer_instance
  let := logSpace_haar c.p c.q
  obtain ⟨U, hU, C, hC⟩ := hub
  have h0 : (0 : Ambient c.p c.q) ∈ ball 0 1 := mem_ball_self zero_lt_one
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp ((c.continuousAt_map h0).preimage_mem_nhds hU)
  let R := min 1 δ
  have hR : 0 < R := lt_min zero_lt_one hδ
  have hr : 0 < R / 8 := by positivity
  have hr1 : R / 8 ≤ 1 := by linarith [show R ≤ 1 from min_le_left _ _]
  have hV := c.image_mem_nhds h0 (ball_mem_nhds _ hr)
  obtain ⟨D, hD⟩ := h _ hV
  obtain ⟨P, _, hP⟩ := c.exists_potential_bound
  filter_upwards [hV] with y hy
  intro hyr W hW
  obtain ⟨w, hw, rfl⟩ := hy
  have hw' := ball_subset_ball hr1 hw
  obtain ⟨i, hi⟩ := M.regular_in_chart hc hw' hyr
  have hw0 (j : Option (Fin c.p)) : w.1 j = 0 := by
    rw [Subsingleton.elim j i]
    exact hi.2.1
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.mp ((c.continuousAt_map hw').preimage_mem_nhds hW)
  let y : LogSpace c.p c.q := (0, w.2)
  have hy : y ∈ ball 0 (R / 8) := regular_ball hr hw rfl
  let s := min (R / 8) ρ
  have hs : 0 < s := lt_min hr hρ
  let μ : Measure (LogSpace c.p c.q) := volume
  refine ⟨(μ.real (ball 0 (R/2)) / μ.real (ball 0 s) + 1) * (C + D + 2 * P) - C, ?_⟩
  have he : Tendsto (fun n => ‖t n / c.a‖) l (𝓝 0) := by
    simpa only [zero_div, norm_zero] using ((ht.mono_right nhdsWithin_le_nhds).div_const c.a).norm
  filter_upwards [hu, hC, hD, ht.eventually self_mem_nhdsWithin,
      ht.eventually (c.eventually_length 1),
      (tendsto_logLength.comp ht).eventually (eventually_gt_atTop 0),
      he.eventually (gt_mem_nhds hs)] with n hn hCn hDn ht₀ hT hL hsmall
  have hsm : ‖t n / c.a‖ < s := hsmall
  obtain ⟨_, ⟨hf, a, ha, rfl⟩, hgood⟩ := hDn
  obtain ⟨z, heq, _⟩ := M.exists_lift hc ht₀ (ball_subset_ball hr1 ha) hf
  have hz : z ∈ ball 0 (R / 8) := regular_ball hr ha (congrArg Prod.snd heq)
  have hzy : ball y s ⊆ ball z (R / 2) := by
    apply ball_subset_ball'
    rw [mem_ball] at hy hz
    linarith [show s ≤ R / 8 from min_le_left _ _, dist_triangle y 0 z,
      dist_comm (0 : LogSpace c.p c.q) z]
  have hzR : ball z (R / 2) ⊆ ball 0 R := by
    apply ball_subset_ball'
    rw [mem_ball] at hz
    linarith
  have hmem : ball z (R/2) ⊆ tube c.p c.q (c.length (t n)) :=
    hzR.trans (regular_tube (min_le_left _ _) (zero_lt_one.trans_le hT.1))
  have hmap {v} (hv : v ∈ ball z (R/2)) : logParam (t n / c.a) v ∈ ball 0 R := by
    have hsR : s ≤ R := by linarith [show s ≤ R / 8 from min_le_left _ _]
    exact regular_logParam_mem (fun _ => rfl) hR (hsm.trans_le hsR) (hzR hv)
  obtain ⟨v, hv, hfinal⟩ := scaled_move μ (by positivity) hs hzy hL
    ((hn.2.2 c hc).mono hmem)
    (fun v hv => hP _ (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) (hmap hv))))
    (fun v hv => hCn _ ⟨M.lift_mem_fibre hc ht₀ (hmem hv),
      hδU (ball_subset_ball (min_le_right _ _) (hmap hv))⟩)
    (show ((b n - D / logLength (t n) : ℝ) : EReal) ≤ u n (c.lift (t n) z) by
      rwa [Chart.lift, heq])
  refine ⟨c.lift (t n) v, ⟨M.lift_mem_fibre hc ht₀ (hmem (hzy hv)), ?_⟩, hfinal⟩
  exact hρW (ball_subset_ball (min_le_right _ _) (regular_logParam_mem hw0 hs hsm hv))

/-- Propagate the lower bound throughout a preconnected part of the
regular stratum. The comparison levels `b n` need not converge. -/
theorem goodAt_of_preconnected {S : Set X} (ht : Tendsto t l (𝓝[≠] (0 : ℂ)))
    (hu : ∀ᶠ n in l, M.Normalized (t n) (u n)) (hS : IsPreconnected S)
    (hreg : S ⊆ M.regular) (hub : ∀ x ∈ S, M.UpperAt l t u b x)
    {x : X} (hx : x ∈ S) (h : M.GoodAt l t u b x) :
    ∀ y ∈ S, M.GoodAt l t u b y := by
  let V := {y | ∀ᶠ z in 𝓝 y, z ∈ M.regular → M.GoodAt l t u b z}
  let W := {y | M.GoodAt l t u b y}ᶜ
  have hV : IsOpen V := isOpen_setOfPred_eventually_nhds
  have hW : IsOpen W := (M.isClosed_goodAt l t u b).isOpen_compl
  have hcov : S ⊆ V ∪ W := by
    intro y hy
    by_cases hgood : M.GoodAt l t u b y
    · exact Or.inl (hgood.eventually_regular ht hu (hreg hy) (hub y hy))
    · exact Or.inr hgood
  intro y hy
  by_contra hbad
  obtain ⟨z, hz, hzV, hzW⟩ := hS V W hV hW hcov
    ⟨x, hx, h.eventually_regular ht hu (hreg hx) (hub x hx)⟩ ⟨y, hy, hbad⟩
  exact hzW (Filter.Eventually.self_of_nhds hzV (hreg hz))

end Model

end UniformSkoda
