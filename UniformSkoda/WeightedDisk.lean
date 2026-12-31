module

public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# Holomorphic division in a family of discs

For the factorization used in Li, §3.1, we need division by a coordinate
in a family of one-variable slices. The maximum modulus principle gives
joint continuity of divided differences, even at the origin. Applied to
the reciprocal on a disc, it shows that a zero at the origin persists
when the nearby slices have no zeros outside the origin.
-/

public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace UniformSkoda.Disk

variable {X : Type*} [TopologicalSpace X] {x : X} {F : X → ℂ → ℂ}

private theorem continuousAt_dslope_of_ne {z : ℂ} (hz : z ≠ 0)
    (h0 : ContinuousAt (Function.uncurry F) (x, 0))
    (h : ContinuousAt (Function.uncurry F) (x, z)) :
    ContinuousAt (fun p : X × ℂ => dslope (F p.1) 0 p.2) (x, z) := by
  have hc : ContinuousAt (fun p : X × ℂ => F p.1 0) (x, z) :=
    h0.comp (x := (x, z)) (f := fun p : X × ℂ => (p.1, 0))
      (continuousAt_fst.prodMk continuousAt_const)
  have hd : ContinuousAt (fun p : X × ℂ => (F p.1 p.2 - F p.1 0) / p.2) (x, z) :=
    (h.sub hc).div continuousAt_snd hz
  apply hd.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually_ne hz] with p hp
  simp only [dslope_of_ne _ hp, slope_def_field, sub_zero]

/-- Divided differences are continuous jointly in the parameter and
the disc variable. -/
theorem continuousAt_dslope (hc : ∀ z ∈ ball (0 : ℂ) 1, ContinuousAt (Function.uncurry F) (x, z))
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableOn ℂ (F y) (ball 0 1))
    {z : ℂ} (hz : z ∈ ball 0 1) :
    ContinuousAt (fun p : X × ℂ => dslope (F p.1) 0 p.2) (x, z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨r, hr, hr1⟩ := exists_between hz1
  have hr0 := (norm_nonneg z).trans_lt hr
  have hD : ∀ᶠ y in 𝓝 x, DifferentiableOn ℂ (dslope (F y) 0) (ball 0 1) :=
    hd.mono fun _ h => (Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).mpr h
  have hdx := hD.self_of_nhds
  refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
  have hsmall : ∀ᶠ y in 𝓝 x, ∀ u ∈ sphere (0 : ℂ) r,
      dist (dslope (F y) 0 u) (dslope (F x) 0 u) < ε / 2 := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually ?_
    intro u hu
    have hu' := mem_sphere_zero_iff_norm.mp hu
    have hu0 : u ≠ 0 := norm_pos_iff.mp (hu'.symm ▸ hr0)
    have hu1 : u ∈ ball 0 1 := mem_ball_zero_iff.mpr (hu'.trans_lt hr1)
    have h1 := continuousAt_dslope_of_ne hu0 (hc _ (mem_ball_self zero_lt_one)) (hc u hu1)
    have h2 : ContinuousAt (fun p : X × ℂ => dslope (F x) 0 p.2) (x, u) :=
      (hdx.continuousOn.continuousAt (isOpen_ball.mem_nhds hu1)).comp continuousAt_snd
    exact (h1.dist h2).eventually_lt continuousAt_const (by simpa using half_pos hε)
  have hrz : z ∈ ball 0 r := mem_ball_zero_iff.mpr hr
  have hlim := Metric.continuousAt_iff'.mp
    (hdx.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)) (ε / 2) (half_pos hε)
  filter_upwards [continuousAt_fst.tendsto.eventually hsmall,
    continuousAt_fst.tendsto.eventually hD,
    continuousAt_snd.tendsto.eventually (isOpen_ball.eventually_mem hrz),
    continuousAt_snd.tendsto.eventually hlim] with p hp hdp hrp hlim'
  have hb : dist (dslope (F p.1) 0 p.2) (dslope (F x) 0 p.2) ≤ ε / 2 := by
    rw [dist_eq_norm]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ((hdp.sub hdx).diffContOnCl_ball (closedBall_subset_ball hr1)) _ (subset_closure hrp)
    rw [frontier_ball _ hr0.ne']
    intro u hu
    simpa only [Pi.sub_apply, dist_eq_norm] using (hp u hu).le
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hb hlim').trans_eq
    (add_halves ε))

/-- If every slice has no zero in the punctured disc, vanishing at the
centre is an open condition in the parameter. -/
theorem zero_persists (hc : ∀ z ∈ ball (0 : ℂ) 1, ContinuousAt (Function.uncurry F) (x, z))
    (h0 : F x 0 = 0) (hne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → F x z ≠ 0) :
    ∀ᶠ y in 𝓝 x, DifferentiableOn ℂ (F y) (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → F y z ≠ 0) → F y 0 = 0 := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hsmall : ∀ᶠ y in 𝓝 x, ∀ u ∈ sphere (0 : ℂ) r, ‖F y 0‖ < ‖F y u‖ := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually ?_
    intro u hu
    have hu' := mem_sphere_zero_iff_norm.mp hu
    have hu0 : u ≠ 0 := norm_pos_iff.mp (hu'.symm ▸ hr)
    have hu1 : u ∈ ball 0 1 := mem_ball_zero_iff.mpr (hu'.trans_lt hr1)
    have h1 : ContinuousAt (fun p : X × ℂ => F p.1 0) (x, u) :=
      (hc _ (mem_ball_self zero_lt_one)).comp (x := (x, u))
        (f := fun p : X × ℂ => (p.1, 0)) (continuousAt_fst.prodMk continuousAt_const)
    exact h1.norm.eventually_lt (hc u hu1).norm (by
      simpa only [Function.uncurry_apply_pair, h0, norm_zero] using
        norm_pos_iff.mpr (hne u hu1 hu0))
  filter_upwards [hsmall] with y hy
  intro hd hn
  by_contra hbad
  have hall : ∀ z ∈ ball (0 : ℂ) 1, F y z ≠ 0 := by
    intro z hz
    by_cases h : z = 0
    · exact h.symm ▸ hbad
    · exact hn z hz h
  obtain ⟨u, hu, hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    (nonempty_ball.mpr hr) ((hd.inv hall).diffContOnCl_ball
      (closedBall_subset_ball (x := (0 : ℂ)) hr1))
  rw [frontier_ball _ hr.ne'] at hu
  have h := hm (subset_closure (mem_ball_self hr))
  simp only [Function.comp_apply, Pi.inv_apply, norm_inv] at h
  exact (not_le.mpr (hy u hu)) ((inv_le_inv₀ (norm_pos_iff.mpr hbad)
    ((norm_nonneg _).trans_lt (hy u hu))).mp h)

/-- A jointly continuous family with holomorphic nearby slices has a
holomorphic limiting slice. -/
theorem differentiableOn_limit (hc : ∀ z ∈ ball (0 : ℂ) 1,
    ContinuousAt (Function.uncurry F) (x, z))
    {l : Filter X} [l.NeBot] (hl : l ≤ 𝓝 x)
    (hd : ∀ᶠ y in l, DifferentiableOn ℂ (F y) (ball 0 1)) :
    DifferentiableOn ℂ (F x) (ball 0 1) := by
  have hlim : TendstoLocallyUniformlyOn F (F x) l (ball 0 1) := by
    refine isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun z hz => ?_
    have h1 : ContinuousAt (fun p : X × ℂ => F x p.2) (x, z) :=
      (hc z hz).comp (x := (x, z)) (f := fun p : X × ℂ => (x, p.2))
        (continuousAt_const.prodMk continuousAt_snd)
    have h2 := (h1.prodMk (hc z hz)).tendsto
    rw [nhds_prod_eq] at h2
    exact (h2.mono_left (Filter.prod_mono hl le_rfl)).mono_right (nhds_le_uniformity _)
  exact hlim.differentiableOn hd isOpen_ball

end UniformSkoda.Disk
