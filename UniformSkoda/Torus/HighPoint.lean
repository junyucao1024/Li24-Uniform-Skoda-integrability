module

public import UniformSkoda.Torus.Average
public import UniformSkoda.Forms.CoordinatePshLog

/-!
# A high point from a torus mean

Li, Lemma 2.6. A uniform bound on the mean deficit of the corrected
potential gives a high point of the original potential on the same
logarithmic slice. The argument also applies to potentials with poles.
-/

public section
noncomputable section

open Metric Set
open scoped ENNReal

namespace UniformSkoda.Chart

/-- On a slice of depth `r`, the logarithms of the moduli are `-r`.
If the original potential were at most `-(B + 1)` everywhere on the
slice, lowering the reference height by `B + 1` would leave a
nonnegative mean deficit. -/
theorem slicePoint_of_meanDeficit {X : Type*} [TopologicalSpace X] {c : Chart X}
    {t : ℂ} {u : X → EReal} {r : Fin c.p → ℝ} {P B : ℝ}
    (ht : t ≠ 0) (hL : 1 ≤ logLength t) (hr : Inside (c.length t) r)
    (hP : ∀ z ∈ closedBall 0 1, |c.pot z| ≤ P) (hB : 0 ≤ B)
    (h : Torus.meanDeficit (c.coordinatePotential t u) P (1/4) (-r) ≤ ENNReal.ofReal B) :
    SlicePoint (u ∘ c.lift t) r (-(B + 1)) := by
  apply slicePoint_of_not_bound
  intro hs
  have hm (w : Fin c.q → ℂ) (hw : w ∈ ball 0 (1/4)) (a : Torus.Phase c.p) :
      c.coordinatePotential t u (Torus.point (-r) w a) ≤ ((P - (B + 1) : ℝ) : EReal) := by
    let z := Torus.point (-r) w a
    let ζ : LogSpace c.p c.q := (fun i => -Complex.log (z.1 i), w)
    have he : polarProjection ζ = z := by
      refine Prod.ext (funext fun i => ?_) rfl
      have hn : z.1 i ≠ 0 := norm_pos_iff.mp (by
        simp only [z, Torus.norm_point]
        exact Real.exp_pos _)
      simp only [ζ, polarProjection, neg_neg, Complex.exp_log hn]
    have hz : radial ζ = r := by
      funext i
      simp only [radial, ζ, Complex.neg_re, Complex.log_re, z, Torus.norm_point,
        Real.log_exp, Pi.neg_apply, neg_neg]
    have hw' : ‖ζ.2‖ ≤ 1/4 := (mem_ball_zero_iff.mp hw).le
    have hp := hP _ (ball_subset_closedBall (logParam_mem_ball (div_ne_zero ht c.a_ne)
      (hr.mem_tube hz hw')))
    have hdiv : c.pot (logParam (t / c.a) ζ) / logLength t ≤ P :=
      (div_le_div_of_nonneg_right ((le_abs_self _).trans hp) (zero_le_one.trans hL)).trans
        (div_le_self ((abs_nonneg _).trans hp) hL)
    change c.coordinatePotential t u z ≤ _
    rw [← he, coordinatePotential, cartesianFibre_polarProjection,
      show P - (B + 1) = -(B + 1) + P by ring, EReal.coe_add]
    exact add_le_add (hs ζ hz hw') (EReal.coe_le_coe_iff.mpr hdiv)
  have he := Torus.meanDeficit_shift (by norm_num : (0 : ℝ) < 1/4) hm
    (add_nonneg hB zero_le_one)
  rw [sub_add_cancel] at he
  rw [he] at h
  exact (not_le_of_gt (lt_add_one B)) ((ENNReal.ofReal_le_ofReal_iff hB).mp
    (le_trans (le_add_right le_rfl) h))

end UniformSkoda.Chart
