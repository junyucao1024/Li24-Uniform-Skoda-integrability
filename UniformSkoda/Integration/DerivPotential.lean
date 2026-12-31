module

public import UniformSkoda.Integration.DerivRules
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

/-!
# The differential identities for a local Kähler potential

Li §2.3, Proposition 2.4. Our matrix convention places the
antiholomorphic index first. Equality to the mixed Hessian is needed
only on the open set under consideration.
-/

public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace UniformSkoda.Integration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {U : Set (ι → ℂ)} {x : ι → ℂ}
  {H : (ι → ℂ) → Matrix ι ι ℂ} {φ : (ι → ℂ) → ℝ}

/-- The real condition on a potential gives Hermitian symmetry. -/
theorem star_dd_ofReal (i j : ι) (hφ : ContDiffAt ℝ 2 φ x) :
    star (dd i j (fun y => (φ y : ℂ)) x) = dd j i (fun y => (φ y : ℂ)) x := by
  let f := fun y => (φ y : ℂ)
  have hf : ContDiffAt ℝ 2 f x := Complex.ofRealCLM.contDiff.contDiffAt.comp x hφ
  have he : (fun y => star (dzbar j f y)) = dz j f := by
    funext y
    rw [← dz_star]
    simp [f]
  change star (dz i (dzbar j f) x) = dz j (dzbar i f) x
  rw [← dzbar_star, he, dz_dzbar_comm j i hf]

theorem isHermitian_of_potential (hφ : ContDiffAt ℝ 2 φ x)
    (hH : ∀ i j, H x j i = dd i j (fun y => (φ y : ℂ)) x / 4) :
    (H x).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun i j => ?_)
  rw [hH i j, hH j i, star_div₀, star_dd_ofReal i j hφ]
  norm_num

theorem contDiffOn_entry_of_potential (ho : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hH : ∀ x ∈ U, ∀ i j, H x j i = dd i j (fun y => (φ y : ℂ)) x / 4) (i j : ι) :
    ContDiffOn ℝ ∞ (fun y => H y i j) U := by
  have hf : ContDiffOn ℝ ∞ (fun y => (φ y : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hφ
  exact ((contDiffOn_dd j i ho hf).div_const 4).congr fun y hy => hH y hy j i

/-- Closedness in the holomorphic indices follows by commuting derivatives. -/
theorem kahler_of_potential (ho : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hH : ∀ x ∈ U, ∀ i j, H x j i = dd i j (fun y => (φ y : ℂ)) x / 4)
    (x : ι → ℂ) (hx : x ∈ U) (i k j : ι) :
    dz i (fun y => H y k j) x = dz j (fun y => H y k i) x := by
  let f := fun y => (φ y : ℂ)
  have hf : ContDiffOn ℝ ∞ f U := Complex.ofRealCLM.contDiff.comp_contDiffOn hφ
  have hd (j : ι) := ((contDiffOn_dd j k ho hf).contDiffAt
    (ho.mem_nhds hx)).differentiableAt (by simp)
  have he (j : ι) : (fun y => H y k j) =ᶠ[𝓝 x] fun y => dd j k f y / 4 :=
    (ho.eventually_mem hx).mono fun y hy => hH y hy j k
  have hk := ((contDiffOn_dzbar k ho hf).contDiffAt
    (ho.mem_nhds hx)).of_le (m := 2) (by simp)
  rw [dz_congr i (he j), dz_congr j (he i), dz_div_const i (hd j),
    dz_div_const j (hd i)]
  exact congrArg (fun a : ℂ => a / 4) (dz_comm i j hk)

end UniformSkoda.Integration
