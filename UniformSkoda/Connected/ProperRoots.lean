module

public import UniformSkoda.Connected.Projection
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Nearby roots of a specialized monic equation

For a fixed polynomial over the coordinate ring, evaluation at a given
complex number is continuous in the base. If the original value is zero,
the product formula forces a root close to this number after any small
change of base point. The argument includes multiple roots.
-/

public section
noncomputable section

open Polynomial Set Filter Metric Topology

namespace UniformSkoda.Connected

/-- A small value of a monic polynomial bounds the distance to some root. -/
theorem exists_root_of_small_eval {P : ℂ[X]} (hp : P.Monic)
    {z : ℂ} {ε : ℝ} (hε : 0 < ε) (h : ‖P.eval z‖ < ε ^ P.natDegree) :
    ∃ w : ℂ, P.IsRoot w ∧ w ∈ ball z ε := by
  have hs := IsAlgClosed.splits P
  by_contra! hn
  have hd (w : ℂ) (hw : w ∈ P.roots) : ε ≤ ‖z - w‖ := by
    have hne := hn w ((mem_roots hp.ne_zero).mp hw)
    rwa [mem_ball, dist_comm, dist_eq_norm, not_lt] at hne
  have hle := Multiset.prod_map_le_prod_map₀ (fun _ : ℂ => ε) (fun w => ‖z - w‖)
    (fun _ _ => hε.le) hd
  rw [Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots] at hle
  apply h.not_ge
  exact hle.trans_eq (by
    rw [hs.eval_eq_prod_roots_of_monic hp]
    exact P.roots.prod_hom' (normHom : ℂ →*₀ ℝ) (fun w => z - w))

variable {ι : Type}

/-- Evaluation at a fixed complex number varies continuously with the
coefficients of a polynomial over the affine base. -/
theorem continuous_specialize_at (P : Polynomial (MvPolynomial ι ℂ)) (z : ℂ) :
    Continuous (fun x => (specialize P x).eval z) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [specialize, Polynomial.map_add, eval_add] at hp hq ⊢
    exact hp.add hq
  | monomial n r =>
    simp only [specialize, map_monomial, eval_monomial]
    exact r.continuous_eval.mul continuous_const

/-- Nearby specialized polynomials have a root in any given neighbourhood
of the original root, without any separability assumption. -/
theorem eventually_near_root {P : Polynomial (MvPolynomial ι ℂ)} (hp : P.Monic)
    {x : ι → ℂ} {z : ℂ} (hz : (specialize P x).IsRoot z)
    {V : Set ℂ} (hv : V ∈ 𝓝 z) :
    ∀ᶠ y in 𝓝 x, ∃ w : ℂ, (specialize P y).IsRoot w ∧ w ∈ V := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hv
  have h0 : ‖(specialize P x).eval z‖ < ε ^ P.natDegree := by
    rw [IsRoot.def.mp hz, norm_zero]
    exact pow_pos hε _
  filter_upwards [(continuous_specialize_at P z).norm.continuousAt.eventually (gt_mem_nhds h0)]
    with y hy
  have hd : (specialize P y).natDegree = P.natDegree := hp.natDegree_map _
  obtain ⟨w, hw, hzw⟩ := exists_root_of_small_eval
    (monic_specialize hp y) (z := z) hε (by rwa [hd])
  exact ⟨w, hw, hb hzw⟩

end UniformSkoda.Connected
