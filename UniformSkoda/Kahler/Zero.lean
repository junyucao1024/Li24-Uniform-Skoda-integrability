module

public import UniformSkoda.Kahler.Unique
public import UniformSkoda.Snc.FibrePotential
import PshLines.SmoothPlurisubharmonic
import UniformSkoda.Integration.Cutoff
import UniformSkoda.Integration.Mixed
import UniformSkoda.TransportPsh

/-!
# The zero potential for Li's Kähler background

On each adapted chart the Levi criterion applies locally on the part
where a frame is defined. Pulling back by the inverse chart along a
holomorphic disc gives the submean test, even for discs whose images
need several charts. A single chart at a central point provides a point
on every sufficiently small punctured fibre.
-/

public section
noncomputable section

open Set Metric Filter PshLines UniformSkoda.TestFunction UniformSkoda.Integration
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Snc.Family.KahlerPotentials

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {V : Frame X}

private theorem isOpen_chart (P : S.Polydisc) (V : Frame X) :
    IsOpen (ball 0 1 ∩ P.map ⁻¹' V.domain) :=
  (P.map.continuousOn.mono (ball_subset_closedBall.trans P.source)).isOpen_inter_preimage
    isOpen_ball V.isOpen

/-- The local potential is PSH on the intersection of its domain with
each adapted polydisc. Only a neighbourhood of each test point needs a
smooth extension to the whole vector space. -/
theorem pshOn_chart (h : S.KahlerPotentials) (P : S.Polydisc) (hv : V ∈ S.frames) :
    PlurisubharmonicOn (fun w => (V.pot (P.map w) : EReal)) (ball 0 1 ∩ P.map ⁻¹' V.domain) := by
  have ho := isOpen_chart P V
  have hd : ContDiffOn ℝ 2 (V.pot ∘ P.map) (ball 0 1 ∩ P.map ⁻¹' V.domain) :=
    fun w hw => ((h.smooth P V hv w (ball_subset_closedBall hw.1) hw.2).of_le
      (by simp)).contDiffWithinAt
  intro z hz
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  obtain ⟨g, hg, he⟩ := extend_smooth_near (n := 2) (isCompact_closedBall z r) ho hs hd
  have hp : PlurisubharmonicOn (fun w => (g w : EReal)) (ball z r) := by
    apply plurisubharmonicOn_of_levi_nonneg hg isOpen_ball
    intro w hw v
    by_cases hn : v = 0
    · simp [hn]
    have hw' := ball_subset_closedBall hw
    have hpos := h.positive P V hv w (ball_subset_closedBall (hs hw').1) (hs hw').2 v hn
    rw [← levi_congr (he w hw') v, levi_eq_four_mul] at hpos
    linarith
  apply (hp z (mem_ball_self hr)).congr
  exact (he z (mem_closedBall_self hr.le)).fun_comp (fun y : ℝ => (y : EReal))

/-- The chart through the image of a disc point may depend on that
point. A single frame supplies the potential along the whole disc. -/
theorem pshOn_disc (h : S.KahlerPotentials) (hv : V ∈ S.frames)
    {Ω : Set ℂ} (ho : IsOpen Ω) {f : ℂ → X}
    (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ω f Ω) (hm : MapsTo f Ω V.domain)
    (hc : ∀ z ∈ Ω, ∃ P : S.Polydisc, f z ∈ P.map '' ball 0 1) :
    PlurisubharmonicOn (fun z => (V.pot (f z) : EReal)) Ω := by
  intro z hz
  obtain ⟨P, hp⟩ := hc z hz
  let W := Ω ∩ f ⁻¹' (P.map '' ball 0 1)
  have hw : IsOpen W := hf.continuousOn.isOpen_inter_preimage ho
    (P.map.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans P.source))
  let g := P.map.symm ∘ f
  have hg (y : ℂ) (hy : y ∈ W) :
      g y ∈ ball 0 1 ∩ P.map ⁻¹' V.domain ∧ P.map (g y) = f y ∧ DifferentiableAt ℂ g y := by
    obtain ⟨w, hw, he⟩ := hy.2
    have hgw : g y = w := by rw [show g y = P.map.symm (f y) from rfl, ← he,
      P.map.left_inv (P.source (ball_subset_closedBall hw))]
    have hi := P.inverse w (ball_subset_closedBall hw)
    rw [he] at hi
    refine ⟨hgw.symm ▸ (show w ∈ ball 0 1 ∩ P.map ⁻¹' V.domain from
      ⟨hw, show P.map w ∈ V.domain by rw [he]; exact hm hy.1⟩), by rw [hgw, he], ?_⟩
    exact (contMDiffAt_iff_contDiffAt.mp
      (hi.comp y (hf.contMDiffAt (ho.mem_nhds hy.1)))).analyticAt.differentiableAt
  have hd : DifferentiableOn ℂ g W := fun y hy => (hg y hy).2.2.differentiableWithinAt
  have hs := psh_comp_holomorphic (isOpen_chart P V) hw (h.pshOn_chart P hv) hd
    (fun y hy => (hg y hy).1)
  have hz' : z ∈ W := ⟨hz, hp⟩
  apply (hs z hz').congr
  filter_upwards [hw.eventually_mem hz'] with y hy
  simp only [Function.comp_apply, (hg y hy).2.1]

/-- The zero function belongs to the normalized class on every
sufficiently small nonzero fibre of a family with a central component. -/
theorem eventually_fibreNormalized_zero (h : S.KahlerPotentials) (hne : Nonempty I) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.FibreNormalized t (fun _ => 0) := by
  obtain ⟨i⟩ := hne
  obtain ⟨x, hx⟩ := S.nonempty i
  obtain ⟨c, hc, _⟩ := S.model.centred x (S.vertical i hx)
  obtain ⟨s, hs, hcover⟩ := S.model.finite_cover
  filter_upwards [self_mem_nhdsWithin, c.eventually_length (c.p + 1), hcover,
    tendsto_logLength.eventually (eventually_gt_atTop 0)] with t ht hT hcov hL
  let r := vertex (p := c.p) (c.length t) none
  have hr : Inside (c.length t) r := vertex_inside hT.1 none
  have hn : Nonempty (S.fibre t) := ⟨⟨c.lift t (shift c.q r),
    S.model.lift_mem_fibre hc ht (hr.mem_tube rfl (by simp [shift]))⟩⟩
  refine ⟨upperSemicontinuous_const, by rw [range_const, sSup_singleton], ?_⟩
  intro V hv Ω ho f hf hm
  have hcov' (z : ℂ) (_ : z ∈ Ω) : ∃ P : S.Polydisc, (f z).val ∈ P.map '' ball 0 1 := by
    obtain ⟨D, hD, hz⟩ := mem_iUnion₂.mp (hcov (f z).property)
    have hm' := image_mono (f := D.map) D.coreDomain_subset hz
    obtain ⟨P, W, _, hw, rfl⟩ := hs D hD
    exact ⟨P, hm'⟩
  have hp := h.pshOn_disc hv ho hf hm hcov'
  simpa only [Function.comp_apply, zero_add, ← EReal.coe_mul, inv_mul_eq_div] using
    circleSubmeanOn_of_psh (plurisubharmonicOn_pos_mul hp (inv_pos.mpr hL))

end UniformSkoda.Snc.Family.KahlerPotentials
