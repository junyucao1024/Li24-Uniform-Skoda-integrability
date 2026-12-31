module

public import UniformSkoda.Integration.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-!
# Wirtinger calculus for the local integration by parts

Li §2.3, Proposition 2.4. All regularity in this file is real regularity.
The commutators follow from symmetry of the real second derivative.
-/

public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace UniformSkoda.Integration

variable {ι : Type*} [DecidableEq ι]
  {f g : (ι → ℂ) → ℂ} {x : ι → ℂ} {U : Set (ι → ℂ)} {m n : ℕ∞ω}

theorem dz_congr (i : ι) (he : f =ᶠ[𝓝 x] g) : dz i f x = dz i g x := by
  simp only [dz, he.fderiv_eq (𝕜 := ℝ)]

theorem dzbar_congr (i : ι) (he : f =ᶠ[𝓝 x] g) : dzbar i f x = dzbar i g x := by
  simp only [dzbar, he.fderiv_eq (𝕜 := ℝ)]

@[simp] theorem dz_const (i : ι) (c : ℂ) (x : ι → ℂ) : dz i (fun _ => c) x = 0 := by
  simp [dz]

@[simp] theorem dzbar_const (i : ι) (c : ℂ) (x : ι → ℂ) : dzbar i (fun _ => c) x = 0 := by
  simp [dzbar]

theorem dz_add (i : ι) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dz i (fun y => f y + g y) x = dz i f x + dz i g x := by
  simp [dz, fderiv_fun_add hf hg]
  ring

variable [Fintype ι]

theorem dz_mul (i : ι) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dz i (fun y => f y * g y) x = dz i f x * g x + f x * dz i g x := by
  simp [dz, fderiv_fun_mul hf hg]
  ring

theorem dzbar_mul (i : ι) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dzbar i (fun y => f y * g y) x = dzbar i f x * g x + f x * dzbar i g x := by
  simp [dzbar, fderiv_fun_mul hf hg]
  ring

theorem dz_div_const (i : ι) (hf : DifferentiableAt ℝ f x) (c : ℂ) :
    dz i (fun y => f y / c) x = dz i f x / c := by
  simp only [div_eq_mul_inv, dz_mul i hf (differentiableAt_const _), dz_const,
    mul_zero, add_zero]

omit [Fintype ι] in
theorem dz_sum {κ : Type*} (i : ι) {s : Finset κ} {F : κ → (ι → ℂ) → ℂ}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (F j) x) :
    dz i (fun y => ∑ j ∈ s, F j y) x = ∑ j ∈ s, dz i (F j) x := by
  simp [dz, fderiv_fun_sum hf, Finset.mul_sum, Finset.sum_sub_distrib]

theorem dzbar_star (i : ι) (f : (ι → ℂ) → ℂ) (x : ι → ℂ) :
    dzbar i (fun y => star (f y)) x = star (dz i f x) := by
  unfold dzbar dz
  rw [fderiv_star]
  simp

theorem dz_star (i : ι) (f : (ι → ℂ) → ℂ) (x : ι → ℂ) :
    dz i (fun y => star (f y)) x = star (dzbar i f x) := by
  unfold dzbar dz
  rw [fderiv_star]
  simp [sub_eq_add_neg]

theorem contDiffAt_dz (i : ι) (hf : ContDiffAt ℝ n f x) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (dz i f) x :=
  let h := hf.fderiv_right hmn
  (h.clm_apply contDiffAt_const).sub (contDiffAt_const.mul (h.clm_apply contDiffAt_const))

theorem contDiffAt_dzbar (i : ι) (hf : ContDiffAt ℝ n f x) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (dzbar i f) x :=
  let h := hf.fderiv_right hmn
  (h.clm_apply contDiffAt_const).add (contDiffAt_const.mul (h.clm_apply contDiffAt_const))

theorem contDiffOn_dz (i : ι) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (dz i f) U :=
  fun _ hx => (contDiffAt_dz i (hf.contDiffAt (ho.mem_nhds hx)) (by simp)).contDiffWithinAt

theorem contDiffOn_dzbar (i : ι) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (dzbar i f) U :=
  fun _ hx => (contDiffAt_dzbar i (hf.contDiffAt (ho.mem_nhds hx)) (by simp)).contDiffWithinAt

theorem contDiffOn_dd (i j : ι) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (dd i j f) U :=
  contDiffOn_dz i ho (contDiffOn_dzbar j ho hf)

theorem fderiv_dz_apply (hf : ContDiffAt ℝ 2 f x) (i : ι) (v : ι → ℂ) :
    fderiv ℝ (dz i f) x v = fderiv ℝ (fderiv ℝ f) x v (axis i) -
      Complex.I * fderiv ℝ (fderiv ℝ f) x v (Complex.I • axis i) := by
  have hd := ((hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have h₁ := hd.clm_apply (hasFDerivAt_const (axis i) x)
  have h₂ := hd.clm_apply (hasFDerivAt_const (Complex.I • axis i) x)
  unfold dz
  rw [(h₁.fun_sub (h₂.const_mul Complex.I)).fderiv]
  simp

theorem fderiv_dzbar_apply (hf : ContDiffAt ℝ 2 f x) (i : ι) (v : ι → ℂ) :
    fderiv ℝ (dzbar i f) x v = fderiv ℝ (fderiv ℝ f) x v (axis i) +
      Complex.I * fderiv ℝ (fderiv ℝ f) x v (Complex.I • axis i) := by
  have hd := ((hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have h₁ := hd.clm_apply (hasFDerivAt_const (axis i) x)
  have h₂ := hd.clm_apply (hasFDerivAt_const (Complex.I • axis i) x)
  unfold dzbar
  rw [(h₁.fun_add (h₂.const_mul Complex.I)).fderiv]
  simp

theorem dz_comm (i j : ι) (hf : ContDiffAt ℝ 2 f x) :
    dz i (dz j f) x = dz j (dz i f) x := by
  have hs := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [dz]
  conv_rhs => rw [dz]
  simp only [fderiv_dz_apply hf]
  rw [hs.eq (axis i) (axis j), hs.eq (axis i) (Complex.I • axis j),
    hs.eq (Complex.I • axis i) (axis j), hs.eq (Complex.I • axis i) (Complex.I • axis j)]
  ring

theorem dz_dzbar_comm (i j : ι) (hf : ContDiffAt ℝ 2 f x) :
    dz i (dzbar j f) x = dzbar j (dz i f) x := by
  have hs := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [dz]
  conv_rhs => rw [dzbar]
  simp only [fderiv_dz_apply hf, fderiv_dzbar_apply hf]
  rw [hs.eq (axis i) (axis j), hs.eq (axis i) (Complex.I • axis j),
    hs.eq (Complex.I • axis i) (axis j), hs.eq (Complex.I • axis i) (Complex.I • axis j)]
  ring

end UniformSkoda.Integration
