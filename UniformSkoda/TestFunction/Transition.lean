module

public import UniformSkoda.TestFunction.DivisorTransition
public import UniformSkoda.TestFunction.Tangent
public import UniformSkoda.TestFunction.Metric

/-!
# Tangents, frames and Levi traces on SNC chart overlaps

Li §2.1, Lemma 2.1. The same point can be described in adapted charts
with different numbers of local factors. The differential of the
transition intertwines the product maps and identifies their kernels.
It transports orthonormal frames for compatible ambient metrics.
The Levi trace of a function on the total space agrees in both charts
on the corresponding frames.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda.TestFunction
open scoped Topology

namespace UniformSkoda.Snc.Family.Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d n : ℕ} {S : Family E X I d}
    (P R : S.Polydisc) {z : Ambient P.p P.q} {w : Ambient R.p R.q}
    (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1) (he : R.map w = P.map z)

include hz hw he

/-- Value of the coordinate transition at the prescribed point. -/
theorem transition_eq : (R.map.symm ∘ P.map) z = w := by
  exact tendsto_nhds_unique (analyticAt_transition hz hw he.symm).continuousAt.tendsto
    (transition_tendsto hz hw he.symm)

/-- The coordinate transition is holomorphic and in particular twice
continuously differentiable over the complex field. -/
theorem transition_contDiffAt : ContDiffAt ℂ 2 (R.map.symm ∘ P.map) z :=
  (analyticAt_transition hz hw he.symm).contDiffAt

/-- The transition and its inverse compose to the identity as germs. -/
theorem transition_left_inverse :
    (P.map.symm ∘ R.map) ∘ (R.map.symm ∘ P.map) =ᶠ[𝓝 z] id := by
  filter_upwards [transition_inverse hz hw he.symm, isOpen_ball.eventually_mem hz] with y hy hy'
  simp only [Function.comp_apply, hy, P.map.left_inv (P.source (ball_subset_closedBall hy')),
    id_eq]

/-- Derivatives in opposite directions are inverse to one another. -/
theorem transition_fderiv_left_inverse (v : Ambient P.p P.q) :
    fderiv ℂ (P.map.symm ∘ R.map) w (fderiv ℂ (R.map.symm ∘ P.map) z v) = v := by
  have ha := analyticAt_transition hz hw he.symm
  have hb := analyticAt_transition hw hz he
  have hb' : DifferentiableAt ℂ (P.map.symm ∘ R.map) ((R.map.symm ∘ P.map) z) := by
    rw [transition_eq P R hz hw he]
    exact hb.differentiableAt
  have hf := (transition_left_inverse P R hz hw he).fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z hb' ha.differentiableAt, transition_eq P R hz hw he, fderiv_id] at hf
  exact congrArg (fun L => L v) hf

/-- The chartwise product formulas represent the same base parameter
on the overlap, also on the singular fibre. -/
theorem transition_productMap :
    productMap R.a ∘ (R.map.symm ∘ P.map) =ᶠ[𝓝 z] productMap P.a := by
  filter_upwards [transition_inverse hz hw he.symm,
    (transition_tendsto hz hw he.symm).eventually (isOpen_ball.eventually_mem hw),
    isOpen_ball.eventually_mem hz] with y hinv hr hp
  change R.a * ∏ j, ((R.map.symm ∘ P.map) y).1 j = P.a * ∏ j, y.1 j
  rw [← R.equation _ (ball_subset_closedBall hr), ← P.equation _ (ball_subset_closedBall hp)]
  exact congrArg S.π hinv

/-- Differential of the fibre equation is natural on overlaps. -/
theorem transition_fderiv_productMap (v : Ambient P.p P.q) :
    fderiv ℂ (productMap R.a) w (fderiv ℂ (R.map.symm ∘ P.map) z v) =
      fderiv ℂ (productMap P.a) z v := by
  have hf := (transition_productMap P R hz hw he).fderiv_eq (𝕜 := ℂ)
  have hd : DifferentiableAt ℂ (productMap R.a) ((R.map.symm ∘ P.map) z) := by
    unfold productMap
    fun_prop
  rw [fderiv_comp z hd (analyticAt_transition hz hw he.symm).differentiableAt,
    transition_eq P R hz hw he] at hf
  exact congrArg (fun L => L v) hf

/-- Membership in the fibre tangent space is preserved in both directions. -/
theorem transition_mem_tangent (v : Ambient P.p P.q) :
    fderiv ℂ (R.map.symm ∘ P.map) z v ∈ tangent R.a w ↔ v ∈ tangent P.a z := by
  change fderiv ℂ (productMap R.a) w (fderiv ℂ (R.map.symm ∘ P.map) z v) = 0 ↔
    fderiv ℂ (productMap P.a) z v = 0
  rw [transition_fderiv_productMap P R hz hw he]

/-- The derivative is a bijection on tangent spaces. No regularity of
the fibre or dimension formula is needed to identify the kernels. -/
theorem transition_tangent :
    BijOn (fderiv ℂ (R.map.symm ∘ P.map) z) (tangent P.a z) (tangent R.a w) := by
  refine ⟨fun v hv => (transition_mem_tangent P R hz hw he v).mpr hv, ?_, ?_⟩
  · intro v _ v' _ h
    rw [← transition_fderiv_left_inverse P R hz hw he v,
      ← transition_fderiv_left_inverse P R hz hw he v', h]
  · intro v hv
    exact ⟨_, (transition_mem_tangent R P hw hz he.symm v).mpr hv,
      transition_fderiv_left_inverse R P hw hz he.symm v⟩

/-- Push forward a unitary frame along a coordinate change preserving
the ambient squared lengths. -/
theorem transition_frame {Q : Ambient P.p P.q → ℝ} {Q' : Ambient R.p R.q → ℝ}
    {e : Fin n → Ambient P.p P.q}
    (hQ : ∀ v, Q' (fderiv ℂ (R.map.symm ∘ P.map) z v) = Q v)
    (hf : IsFrame Q (tangent P.a z) e) :
    IsFrame Q' (tangent R.a w) (fun j => fderiv ℂ (R.map.symm ∘ P.map) z (e j)) := by
  have ht := transition_tangent P R hz hw he
  let L := fderiv ℂ (R.map.symm ∘ P.map) z
  have hsum (c : Fin n → ℂ) : ∑ j, c j • L (e j) = L (∑ j, c j • e j) := by
    rw [map_sum]
    simp only [map_smul]
  refine ⟨fun j => ht.mapsTo (hf.mem j), ?_, ?_⟩
  · intro v hv
    obtain ⟨y, hy, rfl⟩ := ht.surjOn hv
    obtain ⟨c, hc⟩ := hf.span y hy
    exact ⟨c, (hsum c).trans (congrArg L hc)⟩
  · intro c
    exact (congrArg Q' (hsum c)).trans ((hQ _).trans (hf.norm_sq c))

/-- Compare the pullbacks of a function without imposing a manifold
structure on the complement of the charts. -/
theorem transition_comp (h : X → ℝ) :
    h ∘ P.map =ᶠ[𝓝 z] (h ∘ R.map) ∘ (R.map.symm ∘ P.map) := by
  filter_upwards [transition_inverse hz hw he.symm] with y hy
  exact congrArg h hy.symm

/-- The real smoothness required for the Levi trace transfers from
one chart to another. -/
theorem transition_smooth (h : X → ℝ) (hh : ContDiffAt ℝ 2 (h ∘ R.map) w) :
    ContDiffAt ℝ 2 (h ∘ P.map) z := by
  have ha := (transition_contDiffAt P R hz hw he).restrict_scalars ℝ
  have hb : ContDiffAt ℝ 2 (h ∘ R.map) ((R.map.symm ∘ P.map) z) := by
    rwa [transition_eq P R hz hw he]
  exact (hb.comp z ha).congr_of_eventuallyEq (transition_comp P R hz hw he h)

/-- Trace on the pushforward frame. This chain rule holds for every
tuple of vectors and so includes all metric frames. -/
theorem transition_leviTrace (h : X → ℝ) (hh : ContDiffAt ℝ 2 (h ∘ R.map) w)
    (e : Fin n → Ambient P.p P.q) :
    leviTrace (h ∘ P.map) z e =
      leviTrace (h ∘ R.map) w (fun j => fderiv ℂ (R.map.symm ∘ P.map) z (e j)) := by
  have hb : ContDiffAt ℝ 2 (h ∘ R.map) ((R.map.symm ∘ P.map) z) := by
    rwa [transition_eq P R hz hw he]
  rw [leviTrace_congr (transition_comp P R hz hw he h),
    leviTrace_comp hb (transition_contDiffAt P R hz hw he), transition_eq P R hz hw he]

end UniformSkoda.Snc.Family.Polydisc
