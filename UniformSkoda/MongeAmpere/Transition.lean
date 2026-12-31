module

public import UniformSkoda.MongeAmpere.Jacobian
public import UniformSkoda.MongeAmpere.ChartDensity

/-!
# Independence of the charts in the coordinate equation

Only an open overlap is used. No volume, smoothness or probability
information is required outside the two chart sources.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

open ContinuousAlternatingMap UniformSkoda.TestFunction

variable {d n : ℕ} {M : Type*} [TopologicalSpace M]
  {j : M → Point d} {e e' : OpenPartialHomeomorph M (Space n)} {u : M → ℝ}
  {U : Set M} {x : M}

namespace Adapted

variable (he : Adapted j e) (he' : Adapted j e') (hj : Continuous j)
  (hx : x ∈ e.source) (hx' : x ∈ e'.source)

include he he' hj hx hx'

theorem change_at :
    AnalyticAt ℂ (e ∘ e'.symm) (e' x) :=
  he'.transition he hj (e'.map_source hx') (by rwa [e'.left_inv hx'])

omit he he' hj in
theorem change_germ {V : Type*} (u : M → V) :
    u ∘ e'.symm =ᶠ[𝓝 (e' x)] (u ∘ e.symm) ∘ (e ∘ e'.symm) := by
  have ho := e'.symm.continuousAt (e'.map_source hx')
  have hm : e'.symm (e' x) ∈ e.source := by rwa [e'.left_inv hx']
  filter_upwards [ho.eventually (e.eventually_left_inverse hm)] with w hw
  exact congrArg u hw.symm

theorem change_injective {v : Space n} (hv : v ≠ 0) :
    fderiv ℂ (e ∘ e'.symm) (e' x) v ≠ 0 := by
  let ψ := e ∘ e'.symm
  let g := e' ∘ e.symm
  have hψ := he.change_at he' hj hx hx'
  have ha : AnalyticAt ℂ g (ψ (e' x)) := by
    rw [show ψ (e' x) = e x from congrArg e (e'.left_inv hx')]
    exact he'.change_at he hj hx' hx
  have heq : g ∘ ψ =ᶠ[𝓝 (e' x)] id := by
    filter_upwards [change_germ hx hx' e', e'.eventually_right_inverse (e'.map_source hx')] with y h h'
    exact h.symm.trans h'
  have hd := heq.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ ha.differentiableAt hψ.differentiableAt, fderiv_id] at hd
  intro hz
  apply hv
  have h := DFunLike.congr_fun hd v
  change fderiv ℂ g (ψ (e' x)) (fderiv ℂ (e ∘ e'.symm) (e' x) v) = v at h
  exact h.symm.trans (by rw [hz, _root_.map_zero])

theorem change_smooth (hf : ContDiffAt ℝ ∞ (u ∘ e.symm) (e x)) :
    ContDiffAt ℝ ∞ (u ∘ e'.symm) (e' x) := by
  have hψ : ContDiffAt ℂ ∞ (e ∘ e'.symm) (e' x) := (he.change_at he' hj hx hx').contDiffAt
  have hy : (e ∘ e'.symm) (e' x) = e x := congrArg e (e'.left_inv hx')
  exact ((hy.symm ▸ hf : ContDiffAt ℝ ∞ (u ∘ e.symm) ((e ∘ e'.symm) (e' x))).comp _
    (hψ.restrict_scalars ℝ)).congr_of_eventuallyEq (change_germ hx hx' u)

theorem change_positive (hf : ContDiffAt ℝ ∞ (u ∘ e.symm) (e x))
    (hp : (hessian (u ∘ e.symm) (e x)).PosDef) :
    (hessian (u ∘ e'.symm) (e' x)).PosDef := by
  let ψ := e ∘ e'.symm
  have hψ : ContDiffAt ℂ 2 ψ (e' x) := (he.change_at he' hj hx hx').contDiffAt
  have hy : ψ (e' x) = e x := congrArg e (e'.left_inv hx')
  have hf' := (he.change_smooth he' hj hx hx' hf).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  have hf₀ := hf.of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  rw [hessian_eq hf₀] at hp
  rw [hessian_eq hf']
  have hp' := isPositive_iff.mpr ⟨isOneOne_ddbar hf₀, hp⟩
  refine (isPositive_iff.mp (show (ddbar (u ∘ e'.symm) (e' x)).IsPositive from
    ⟨isOneOne_ddbar hf', ?_⟩)).2
  intro v hv
  have h := hp'.2 _ (he.change_injective he' hj hx hx' hv)
  have hfψ : ContDiffAt ℝ 2 (u ∘ e.symm) (ψ (e' x)) := hy.symm ▸ hf₀
  rw [ddbar_eval hf', levi_congr (change_germ hx hx' u), levi_comp hfψ hψ, hy]
  rwa [ddbar_eval hf₀] at h

theorem change_det (hf : ContDiffAt ℝ ∞ (u ∘ e.symm) (e x)) :
    (hessian (u ∘ e'.symm) (e' x)).det.re =
      |(fderiv ℝ (e ∘ e'.symm) (e' x)).det| * (hessian (u ∘ e.symm) (e x)).det.re := by
  have hψ := he.change_at he' hj hx hx'
  have hy : (e ∘ e'.symm) (e' x) = e x := congrArg e (e'.left_inv hx')
  have hf' := (he.change_smooth he' hj hx hx' hf).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  have hfψ : ContDiffAt ℝ 2 (u ∘ e.symm) ((e ∘ e'.symm) (e' x)) := by
    rw [hy]
    exact hf.of_le (by simp)
  have hc := hfψ.comp _ ((show ContDiffAt ℂ 2 _ _ from hψ.contDiffAt).restrict_scalars ℝ)
  rw [hessian_eq hf', complexHessian, ddbar_congr (change_germ hx hx' u),
    ← complexHessian, ← hessian_eq hc, det_hessian_comp hψ hfψ, hy]

end Adapted

end UniformSkoda.MongeAmpere
