module

public import UniformSkoda.Integration.Contraction
public import UniformSkoda.Integration.DerivRules
import Mathlib.Tactic

/-!
# Differentiating a sum of fixed rank-one directions

The coefficients can vary. To obtain a positive distribution we must
keep those coefficients inside the derivatives until after the pairing.
The divergence identities for the adjugate will remove their derivatives
from the sum.
-/

public section
noncomputable section

open Filter Set Complex UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace UniformSkoda.Integration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → ℂ} {m : ℕ}

omit [Fintype ι] in
theorem dd_local {f g : (ι → ℂ) → ℂ} (he : f =ᶠ[𝓝 x] g) (i j : ι) :
    dd i j f x = dd i j g x :=
  dz_congr i <| he.eventuallyEq_nhds.mono fun _ h => dzbar_congr j h

private theorem dzbar_linear (j : ι) (a : Fin m → ℂ) (f : Fin m → (ι → ℂ) → ℂ)
    (hd : ∀ k, DifferentiableAt ℝ (f k) x) :
    dzbar j (fun y => ∑ k, a k * f k y) x = ∑ k, a k * dzbar j (f k) x := by
  have h (k) (_ : k ∈ Finset.univ) : DifferentiableAt ℝ (fun y => a k * f k y) x :=
    (hd k).const_mul _
  calc
    _ = ∑ k, dzbar j (fun y => a k * f k y) x := by
      simp [dzbar, fderiv_fun_sum h, Finset.mul_sum, Finset.sum_add_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [dzbar_mul j (differentiableAt_const (a k)) (hd k), dzbar_const, zero_mul, zero_add]

theorem dd_linear (i j : ι) (a : Fin m → ℂ) (f : Fin m → (ι → ℂ) → ℂ)
    (hd : ∀ k, ContDiffAt ℝ 2 (f k) x) :
    dd i j (fun y => ∑ k, a k * f k y) x = ∑ k, a k * dd i j (f k) x := by
  have he : dzbar j (fun y => ∑ k, a k * f k y) =ᶠ[𝓝 x]
      fun z => ∑ k, a k * dzbar j (f k) z := by
    have h : ∀ᶠ z in 𝓝 x, ∀ k, ContDiffAt ℝ 2 (f k) z :=
      eventually_all.mpr fun k => (hd k).eventually (by decide)
    exact h.mono fun z hz => dzbar_linear j a f
      (fun k => (hz k).differentiableAt (by decide))
  have hb (k) : DifferentiableAt ℝ (dzbar j (f k)) x :=
    (contDiffAt_dzbar j (hd k) (m := 1) (by decide)).differentiableAt (by decide)
  rw [dd, dz_congr i he, dz_sum (F := fun k y => a k * dzbar j (f k) y)
    i (fun k _ => (hb k).const_mul _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [dz_mul i (differentiableAt_const _) (hb k), dz_const, zero_mul, zero_add]
  rfl

/-- The sum of mixed derivatives becomes a sum of directional Laplacians
on the nonnegative scalar tests `ψ * c k`. -/
theorem differentiate_cone {M : (ι → ℂ) → Matrix ι ι ℂ}
    {v : Fin m → ι → ℂ} {c : Fin m → (ι → ℂ) → ℝ} {ψ : (ι → ℂ) → ℝ}
    (he : ∀ᶠ y in 𝓝 x, ∀ i j, M y i j = ∑ k, (c k y : ℂ) * v k i * star (v k j))
    (hc : ∀ k, ContDiffAt ℝ 2 (c k) x) (hψ : ContDiffAt ℝ 2 ψ x) :
    (∑ i, ∑ j, dd i j (fun y => M y i j * (ψ y : ℂ)) x).re =
      ∑ k, levi (fun y => ψ y * c k y) x (v k) := by
  let f := fun k y => ((ψ y * c k y : ℝ) : ℂ)
  have hf (k) : ContDiffAt ℝ 2 (f k) x :=
    ofRealCLM.contDiff.contDiffAt.comp x (hψ.mul (hc k))
  have eq (i j) : dd i j (fun y => M y i j * (ψ y : ℂ)) x =
      ∑ k, v k i * star (v k j) * dd i j (f k) x := by
    rw [← dd_linear i j (fun k => v k i * star (v k j)) f hf]
    apply dd_local
    filter_upwards [he] with y hy
    rw [hy i j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [f, Complex.ofReal_mul]
    ring
  simp only [eq]
  rw [sum_matrix_order, re_sum]
  exact Finset.sum_congr rfl fun k _ => sum_dd_eq_levi (hψ.mul (hc k)) (v k)

end UniformSkoda.Integration
