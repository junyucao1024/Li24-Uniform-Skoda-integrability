module

public import UniformSkoda.MongeAmpere.Local

/-!
# Holomorphic units in potentials

The logarithm of the modulus is smooth with zero complex Hessian.
This applies to changes of frame and to the graph coefficient of the
canonical form.
-/

public section
noncomputable section

open ContinuousAlternatingMap
open scoped ContDiff

namespace UniformSkoda.MongeAmpere

open UniformSkoda.TestFunction

variable {n : ℕ} {g : Space n → ℂ} {z : Space n}

theorem smooth_log_norm (ha : AnalyticAt ℂ g z) (hn : g z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => Real.log ‖g w‖) z :=
  (((show ContDiffAt ℂ ∞ g z from ha.contDiffAt).restrict_scalars ℝ).norm ℂ hn).log
    (norm_ne_zero_iff.mpr hn)

theorem ddbar_log_norm (ha : AnalyticAt ℂ g z) (hn : g z ≠ 0) :
    ddbar (fun w => Real.log ‖g w‖) z = 0 := by
  have hd := (smooth_log_norm ha hn).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  apply form_ext (isOneOne_ddbar hd) isOneOne_zero
  intro v
  rw [ddbar_eval hd, levi_log_norm ha hn]
  simp

theorem unit_ddbar (b : ℝ) (ha : AnalyticAt ℂ g z) (hn : g z ≠ 0) :
    ddbar (fun w => b + (Real.log ‖g w‖ + Real.log ‖g w‖)) z = 0 := by
  have hd := (smooth_log_norm ha hn).of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)
  let l := fun w => Real.log ‖g w‖
  have he : (fun w => b + (Real.log ‖g w‖ + Real.log ‖g w‖)) = fun w => (l + l) w + b :=
    funext fun _ => add_comm _ _
  rw [he, ddbar_add_const]
  unfold l
  rw [ddbar_add hd hd, ddbar_log_norm ha hn, add_zero]

end UniformSkoda.MongeAmpere
