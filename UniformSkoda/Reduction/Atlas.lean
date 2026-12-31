module

public import UniformSkoda.Reduction.Inverse
public import UniformSkoda.Kummer.Reduction

/-!
# Choosing the analytic atlas on a modification

The charts of a resolved divisor can be made subordinate to any given
neighbourhoods of the centre, for example domains of a projective frame
and of an expression for the canonical form. We include a prescribed
continuous potential on each such neighbourhood. Analytic coordinate
changes imply the compatibility used to bound the multiplicities.
-/

public section
noncomputable section

open Set Metric Filter
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Reduction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {n : ℕ}

/-- A centred analytic normal crossings equation of total dimension `n`.
At this stage the multiplicities are unrestricted positive integers. -/
@[expose] def MonomialAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (n : ℕ) (π : X → ℂ) (x : X) : Prop :=
  ∃ p q : ℕ, p + q + 1 = n ∧ ∃ e : OpenPartialHomeomorph X (Ambient p q),
    x ∈ e.source ∧ e x = 0 ∧ e.target = ball 0 1 ∧
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Ambient p q) ω e e.source ∧
    ContMDiffOn 𝓘(ℂ, Ambient p q) 𝓘(ℂ, E) ω e.symm e.target ∧
    ∃ (a : ℂ) (m : Option (Fin p) → ℕ), a ≠ 0 ∧ (∀ i, 0 < m i) ∧
      ∀ z ∈ ball (0 : Ambient p q) 1, π (e.symm z) = a * ∏ i, z.1 i ^ m i

/-- Holomorphicity and the local coordinate inverse, kept after rescaling. -/
@[expose] def AnalyticChart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (n : ℕ) (d : MonomialChart π) : Prop :=
  d.c.p + d.c.q + 1 = n ∧
    ContMDiffOn 𝓘(ℂ, Ambient d.c.p d.c.q) 𝓘(ℂ, E) ω d.c.map (ball 0 1) ∧
    ∀ z ∈ ball 0 1, HasAnalyticLeftInverseAt (Ambient d.c.p d.c.q) E d.c.map z

/-- Chart transitions are differentiable, also at points with several
vanishing coordinates. -/
theorem compatible_of_analytic {s : Set (MonomialChart π)}
    (h : ∀ d ∈ s, AnalyticChart E n d) : MonomialChart.Compatible s := by
  intro d hd d' hd' z hz z' hz' he
  have hdif := (h d hd).2.1.contMDiffAt (isOpen_ball.mem_nhds hz)
  obtain ⟨g, hg, hleft⟩ := (h d' hd').2.2 z' hz'
  refine ⟨g ∘ d.c.map, ?_, by simp only [Function.comp_apply, he, hleft.self_of_nhds], ?_⟩
  · exact (contMDiffAt_iff_contDiffAt.mp
      (hg.comp_of_eq hdif he)).differentiableAt (by simp)
  obtain ⟨V, hv, ho, hm⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hz') hleft)
  have hn := (d'.c.opens _ ho (hv.trans inter_subset_left)).mem_nhds (mem_image_of_mem _ hm)
  rw [← he] at hn
  filter_upwards [hdif.continuousAt.preimage_mem_nhds hn] with w hw
  obtain ⟨u, hu, he'⟩ := hw
  rw [Function.comp_apply, ← he', (hv hu).2]

/-- Shrink the coordinate domain to lie in a prescribed frame and attach
its potential. The nonzero scalar in the product equation records the
rescaling in every vertical direction, including its multiplicity. -/
theorem MonomialAt.shrink {x : X} (h : MonomialAt E n π x)
    {V : Set X} (hV : V ∈ 𝓝 x) {φ : X → ℝ} (hφ : ContinuousOn φ V) :
    ∃ d : MonomialChart π, d.c.map 0 = x ∧ AnalyticChart E n d ∧
      MapsTo d.c.map (closedBall 0 1) V ∧ d.c.pot = φ ∘ d.c.map := by
  obtain ⟨p, q, hn, e, hx, he0, he, heA, heB, a, m, ha, hm, heq⟩ := h
  have h0 : 0 ∈ e.target := by rw [he]; exact mem_ball_self zero_lt_one
  have h00 : e.symm 0 = x := by rw [← he0, e.left_inv hx]
  have hne : e.symm ⁻¹' V ∈ 𝓝 (0 : Ambient p q) :=
    (e.symm.continuousAt h0).preimage_mem_nhds (by rwa [h00])
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_target.mem_nhds h0) hne)
  have hr0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let L : Ambient p q ≃L[ℂ] Ambient p q :=
    (LinearEquiv.smulOfUnit (Units.mk0 (r : ℂ) hr0)).toContinuousLinearEquiv
  have hL : MapsTo L (closedBall 0 1) (e.target ∩ e.symm ⁻¹' V) := by
    intro z hz
    apply hr'
    change (r : ℂ) • z ∈ closedBall (0 : Ambient p q) r
    rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hr.le).trans_eq (mul_one r)
  let f := e.symm ∘ L
  have hu : MapsTo L (ball 0 1) e.target := fun _ hz => (hL (ball_subset_closedBall hz)).1
  have hf : ContinuousOn f (closedBall 0 1) := e.symm.continuousOn.comp
    L.continuous.continuousOn (fun _ hz => (hL hz).1)
  have hfV : MapsTo f (closedBall 0 1) V := fun _ hz => (hL hz).2
  let b := a * ∏ i, (r : ℂ) ^ m i
  have hb : b ≠ 0 := mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hr0)
  have hfo (U : Set (Ambient p q)) (ho : IsOpen U) (hs : U ⊆ ball 0 1) :
      IsOpen (f '' U) := by
    rw [show f = e.symm ∘ L from rfl, image_comp]
    exact e.symm.isOpen_image_of_subset_source (L.toHomeomorph.isOpenMap _ ho)
      (mapsTo_iff_image_subset.mp (hu.mono_left hs))
  let c : Chart X := ⟨p, q, b, hb, f, hf.mono ball_subset_closedBall, hfo,
    φ ∘ f, hφ.comp hf hfV⟩
  have hinj : InjOn f (ball 0 1) :=
    e.symm.injOn.comp L.injective.injOn hu
  have hm' : ∀ z ∈ ball 0 1, π (f z) = b * ∏ i, z.1 i ^ m i := by
    intro z hz
    change π (e.symm (L z)) = _
    rw [heq _ (he ▸ hu hz)]
    unfold b
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (a * ·) (Finset.prod_congr rfl fun i _ => mul_pow (r : ℂ) (z.1 i) (m i))
  refine ⟨⟨c, m, hm, hinj, hm'⟩, ?_, ⟨hn, ?_, ?_⟩, hfV, rfl⟩
  · change e.symm (L 0) = x
    rwa [map_zero]
  · exact heB.comp (contMDiffOn_iff_contDiffOn.mpr L.contDiff.contDiffOn) hu
  · intro z hz
    have hg := heA.contMDiffAt (e.open_source.mem_nhds (e.map_target (hu hz)))
    refine ⟨L.symm ∘ e, L.symm.contDiff.contDiffAt.contMDiffAt.comp _ hg, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    change L.symm (e (e.symm (L w))) = w
    rw [e.right_inv (hu hw), L.symm_apply_apply]

end UniformSkoda.Reduction
