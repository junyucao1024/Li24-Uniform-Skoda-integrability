module

public import UniformSkoda.Examples.ConicKahlerPullback
public import UniformSkoda.MongeAmpere.Coordinates

/-!
# A formula for the projective plane metric

On a projective curve the determinant has one entry. Its numerator
is the squared norm of the three two-row minors of the lift and its
velocity. We compute in a single affine chart.
-/

public section
noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open UniformSkoda.TestFunction UniformSkoda.MongeAmpere

namespace UniformSkoda.Examples.Cubic

private theorem gram (y z v w : ℂ) :
    (1 + ‖y‖ ^ 2 + ‖z‖ ^ 2) * (‖v‖ ^ 2 + ‖w‖ ^ 2) -
      ‖v * (starRingEnd ℂ) y + w * (starRingEnd ℂ) z‖ ^ 2 =
        ‖v‖ ^ 2 + ‖w‖ ^ 2 + ‖y * w - z * v‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.sq_norm, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_one, ← Complex.mul_conj, map_mul, map_sub, map_add, starRingEnd_self_apply]
  ring

theorem plane_metric {x v : Vec 3} (hx : x 0 = 1) (hv : v 0 = 0) :
    levi (fsPotential 1) x v =
      4 * (‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 + ‖x 1 * v 2 - x 2 * v 1‖ ^ 2) / (sectionMass x) ^ 2 := by
  have hn : x ≠ 0 := fun h => one_ne_zero (hx.symm.trans (congrFun h 0))
  let e := (EuclideanSpace.equiv (Fin 3) ℂ).symm
  have he : e x ≠ 0 := e.map_ne_zero_iff.mpr hn
  have hgram :
      ‖e x‖ ^ 2 * ‖e v‖ ^ 2 - ‖⟪e x, e v⟫_ℂ‖ ^ 2 =
        ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 + ‖x 1 * v 2 - x 2 * v 1‖ ^ 2 := by
    rw [← gram, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [e, PiLp.inner_apply,
      RCLike.inner_apply, Fin.sum_univ_succ, hx, hv, add_assoc]
  rw [levi_fsPotential 1 hn]
  change levi (fun y => Real.log (‖y‖ ^ 2)) (e x) (e v) / (↑(1 : ℕ) : ℝ) = _
  rw [Nat.cast_one, div_one, levi_log_norm_sq he, hgram, sectionMass_eq_norm_sq]

/-- Unit complex coordinate on the one-dimensional model space. -/
@[expose] def direction : Space 1 := EuclideanSpace.single 0 1

theorem det_hessian (p : Space 1 → ℝ) (x : Space 1) :
    (hessian p x).det.re = levi p x direction / 4 := by
  rw [Matrix.det_fin_one]
  simp [hessian, direction, levi, second]

end UniformSkoda.Examples.Cubic
