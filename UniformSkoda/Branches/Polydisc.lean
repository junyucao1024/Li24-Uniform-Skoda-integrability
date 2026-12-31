module

public import UniformSkoda.LogDomain
public import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# Local connectedness off the coordinate hyperplanes

In the base change of a divisor with multiplicities, a small punctured
polydisc in the power coordinates belongs to one branch. The result is
needed around *every* point of the polydisc, including partial crossings.
-/

public section
noncomputable section

open Set Metric Filter
open scoped Topology

namespace UniformSkoda.Branches

variable {p q : ℕ}

/-- Unit polydisc with the vertical hyperplanes removed. -/
@[expose] def punctured (p q : ℕ) : Set (Ambient p q) :=
  {z | z ∈ ball 0 1 ∧ ∀ i, z.1 i ≠ 0}

theorem punctured_subset : punctured p q ⊆ ball 0 1 := fun _ hz => hz.1

theorem isOpen_punctured (p q : ℕ) : IsOpen (punctured p q) := by
  rw [punctured, ofPred_and, ofPred_forall]
  exact isOpen_ball.inter (isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun ((continuous_apply i).comp continuous_fst) continuous_const)

/-- The punctured polydisc is dense in the full one. -/
theorem subset_closure_punctured :
    ball (0 : Ambient p q) 1 ⊆ closure (punctured p q) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hz) (ball_mem_nhds z hε))
  have h (i : Option (Fin p)) : ∃ w : ℂ, w ≠ 0 ∧ dist w (z.1 i) < r := by
    obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.mp (dense_compl_singleton (0 : ℂ) (z.1 i)) r hr
    exact ⟨w, hw, by rwa [dist_comm]⟩
  choose w hw hn using h
  have hm : (w, z.2) ∈ ball z r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hr]
    exact ⟨hn, by simpa⟩
  exact ⟨_, ⟨(hs hm).1, hw⟩, by rw [dist_comm]; exact (hs hm).2⟩

theorem isPreconnected_punctured_disc {r : ℝ} (hr : 0 < r) {a : ℂ}
    (ha : a ≠ 0 → r ≤ ‖a‖) : IsPreconnected (ball a r \ {0}) := by
  by_cases h : a = 0
  · subst a
    have he : ball (0 : ℂ) r \ {0} =
        Complex.exp '' {w : ℂ | w.re < Real.log r} := by
      ext w
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hw, hn⟩
        exact ⟨Complex.log w, by
          simpa [Complex.log_re] using Real.log_lt_log (norm_pos_iff.mpr hn) hw, Complex.exp_log hn⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨by rw [Complex.norm_exp]; exact (Real.lt_log_iff_exp_lt hr).mp hz,
          Complex.exp_ne_zero _⟩
    rw [he]
    exact (convex_halfSpace_re_lt (Real.log r)).isPreconnected.image _
      Complex.continuous_exp.continuousOn
  · have he : ball a r \ {0} = ball a r := by
      refine subset_antisymm sdiff_subset (fun w hw => ⟨hw, ?_⟩)
      rintro rfl
      exact (not_lt_of_ge (ha h)) (by simpa only [mem_ball, dist_zero_left] using hw)
    rw [he]
    exact isPreconnected_ball

/-- Every neighbourhood has a smaller ball whose intersection with the
punctured polydisc is preconnected. -/
theorem exists_preconnected_ball {z : Ambient p q} (hz : z ∈ ball 0 1)
    {U : Set (Ambient p q)} (hU : U ∈ 𝓝 z) :
    ∃ r : ℝ, 0 < r ∧ ball z r ⊆ U ∧ IsPreconnected (ball z r ∩ punctured p q) := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hz) hU)
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, z.1 i ≠ 0 → r ≤ ‖z.1 i‖ := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : z.1 i = 0
    · exact .of_forall fun _ hn => (hn h).elim
    · exact (eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (norm_pos_iff.mpr h))).mono fun _ hr _ => le_of_lt hr
  obtain ⟨r, hr, hrε, he'⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε)).and he)).exists
  have hr' : 0 < r := hr
  have hsub := (ball_subset_ball (x := z) (show r ≤ ε from le_of_lt hrε)).trans hs
  refine ⟨r, hr', hsub.trans inter_subset_right, ?_⟩
  let V := fun i => ball (z.1 i) r \ {0}
  have hprod : ball z r ∩ punctured p q = univ.pi V ×ˢ ball z.2 r := by
    ext w
    rw [mem_inter_iff, show w ∈ punctured p q ↔ w ∈ ball 0 1 ∧ ∀ i, w.1 i ≠ 0 from Iff.rfl]
    have hi : w ∈ ball z r → w ∈ ball 0 1 := fun hw => (hsub hw).1
    simp only [mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hr', mem_prod, Set.mem_pi,
      mem_univ, forall_true_left, V, Set.mem_sdiff, mem_singleton_iff] at hi ⊢
    grind
  rw [hprod]
  exact (isPreconnected_univ_pi fun i => isPreconnected_punctured_disc hr' (he' i)).prod
    isPreconnected_ball

end UniformSkoda.Branches
