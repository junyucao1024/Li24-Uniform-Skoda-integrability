module

public import UniformSkoda.MongeAmpere.Atlas
public import UniformSkoda.Examples.ConicKahlerPullback

/-!
# The rescaled Fubini–Study potential

Li §1 uses the logarithm of a squared length, divided first by the
tensor power and then by the absolute logarithm of the base parameter.
A normalized lift has derivative in the affine slice. Its only possible
radial derivative is zero, excluded by the analytic left inverse.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

open UniformSkoda.TestFunction

variable {d n : ℕ} {M : Type*} [TopologicalSpace M] {j : M → Point d}
  {e e' : OpenPartialHomeomorph M (Space n)}
variable {m : ℕ} {t : ℂ} {z : Space n} {i k : Fin d}

/-- Local potential of Li's background metric on patch `i`. -/
@[expose] def weight (j : M → Point d) (m : ℕ) (t : ℂ) (i : Fin d) (x : M) : ℝ :=
  fsPotential m (lift i (j x)) / logLength t

namespace Adapted

variable (he : Adapted j e) (hj : Continuous j)

include he hj

theorem smooth (hz : z ∈ e.target) (hi : j (e.symm z) ∈ patch i) (m : ℕ) (t : ℂ) :
    ContDiffAt ℝ ∞ (weight j m t i ∘ e.symm) z := by
  have ha : ContDiffAt ℂ ∞ (lift i ∘ j ∘ e.symm) z :=
    (he.analytic_lift hj hz i hi).contDiffAt
  exact ((contDiffAt_fsPotential m (show (lift i ∘ j ∘ e.symm) z ≠ 0 from
    lift_ne_zero hi)).comp z (ha.restrict_scalars ℝ)).div_const _

theorem agree (hz : z ∈ e.target) (hi : j (e.symm z) ∈ patch i) (hk : j (e.symm z) ∈ patch k)
    (m : ℕ) (t : ℂ) (v : Space n) :
    levi (weight j m t k ∘ e.symm) z v = levi (weight j m t i ∘ e.symm) z v := by
  let f := lift i ∘ j ∘ e.symm
  let f' := lift k ∘ j ∘ e.symm
  let a := fun w => (f w k)⁻¹
  have ha := he.analytic_lift hj hz i hi
  have hu : AnalyticAt ℂ a z := analyticAt_rescale hi hk ha
  have hn : a z ≠ 0 := inv_ne_zero ((lift_ne_zero_iff hi).mpr hk)
  have heq : ∀ᶠ w in 𝓝 z, f' w = a w • f w := by
    filter_upwards [(hj.continuousAt.comp (e.symm.continuousAt hz)).eventually
      ((open_patch i).eventually_mem hi)] with w hw
    exact change_lift k hw
  have hf (l : Fin d) (hl : j (e.symm z) ∈ patch l) :
      ContDiffAt ℝ 2 (fsPotential m ∘ lift l ∘ j ∘ e.symm) z :=
    (contDiffAt_fsPotential m (show (lift l ∘ j ∘ e.symm) z ≠ 0 from lift_ne_zero hl)).comp z
      ((show ContDiffAt ℂ 2 _ _ from (he.analytic_lift hj hz l hl).contDiffAt).restrict_scalars ℝ)
  have h := levi_fsWithBase_smul m (show ContDiffAt ℂ 2 f z from ha.contDiffAt)
    (contDiffAt_const (c := (0 : ℂ))) (lift_ne_zero hi) hu hn heq v
  change levi (fun w => (fsPotential m ∘ f') w / logLength t) z v =
    levi (fun w => (fsPotential m ∘ f) w / logLength t) z v
  rw [levi_div_const (hf k hk), levi_div_const (hf i hi)]
  congr 1
  have hzero (u : Space n → Vec d) : fsWithBase m u (fun _ => 0) = fsPotential m ∘ u := by
    funext w
    simp [fsWithBase]
  rw [hzero, hzero] at h
  exact h

theorem positive (hz : z ∈ e.target) (hi : j (e.symm z) ∈ patch i)
    (hm : 0 < m) (ht : 0 < logLength t) {v : Space n} (hv : v ≠ 0) :
    0 < levi (weight j m t i ∘ e.symm) z v := by
  obtain ⟨l, hl, ha, g, hg, hgi⟩ := he z hz
  rw [he.agree hj hz hl hi]
  let f := lift l ∘ j ∘ e.symm
  have hc : ContDiffAt ℂ 2 f z := ha.contDiffAt
  have hf : ContDiffAt ℝ 2 (fsPotential m) (f z) := contDiffAt_fsPotential m (lift_ne_zero hl)
  have he' : g ∘ f =ᶠ[𝓝 z] id := hgi
  have hD := he'.fderiv_eq (𝕜 := ℂ)
  change AnalyticAt ℂ g (f z) at hg
  rw [fderiv_comp z hg.differentiableAt ha.differentiableAt, fderiv_id] at hD
  have hv' : fderiv ℂ f z v ≠ 0 := by
    intro h
    apply hv
    have h' := DFunLike.congr_fun hD v
    change fderiv ℂ g (f z) (fderiv ℂ f z v) = v at h'
    exact h'.symm.trans (by rw [h, map_zero])
  have hnorm : ∀ᶠ w in 𝓝 z, f w l = 1 := by
    filter_upwards [(hj.continuousAt.comp (e.symm.continuousAt hz)).eventually
      ((open_patch l).eventually_mem hl)] with w hw
    exact lift_self hw
  change 0 < levi (fun w => (fsPotential m ∘ f) w / logLength t) z v
  rw [levi_div_const (hf.comp z (hc.restrict_scalars ℝ)), levi_comp hf hc]
  exact div_pos (levi_fsPotential_pos hm l hnorm.self_of_nhds hv'
    (fderiv_normalized_coord ha.differentiableAt l hnorm v)) ht

end Adapted
end UniformSkoda.MongeAmpere
