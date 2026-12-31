module

public import UniformSkoda.Integration.DerivRules
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# The second order product rule for divergence-free coefficients

Li §2.3, Proposition 2.4. The two first-order terms disappear by the two
divergence identities. The remaining zero-order term disappears by
differentiating row divergence on a neighborhood.
-/

public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace UniformSkoda.Integration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {U : Set (ι → ℂ)} {x : ι → ℂ}
  {M : (ι → ℂ) → Matrix ι ι ℂ} {f g ψ : (ι → ℂ) → ℂ}

theorem dd_mul (i j : ι) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    dd i j (fun y => f y * g y) x =
      dd i j f x * g x + dzbar j f x * dz i g x +
        (dz i f x * dzbar j g x + f x * dd i j g x) := by
  have he : dzbar j (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => dzbar j f y * g y + f y * dzbar j g y := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with y hfy hgy
    exact dzbar_mul j (hfy.differentiableAt (by decide)) (hgy.differentiableAt (by decide))
  have hf' := hf.differentiableAt (by decide)
  have hg' := hg.differentiableAt (by decide)
  have hdf := (contDiffAt_dzbar j hf (m := 1) (by decide)).differentiableAt one_ne_zero
  have hdg := (contDiffAt_dzbar j hg (m := 1) (by decide)).differentiableAt one_ne_zero
  unfold dd
  rw [dz_congr i he, dz_add i (hdf.fun_mul hg') (hf'.fun_mul hdg)]
  exact congrArg₂ (· + ·) (dz_mul i hdf hg') (dz_mul i hf' hdg)

/-- The local product identity needs only two derivatives. -/
theorem sum_dd_mul_at (hM : ∀ i j, ContDiffAt ℝ 2 (fun y => M y i j) x)
    (hcol : ∀ j, ∑ i, dz i (fun y => M y i j) x = 0)
    (hrow : ∀ᶠ y in 𝓝 x, ∀ i, ∑ j, dzbar j (fun z => M z i j) y = 0)
    (hψ : ContDiffAt ℝ 2 ψ x) :
    (∑ i, ∑ j, dd i j (fun y => M y i j * ψ y) x) =
      ∑ i, ∑ j, M x i j * dd i j ψ x := by
  have hz (i : ι) : ∑ j, dd i j (fun y => M y i j) x = 0 := by
    let F := fun j => dzbar j (fun y => M y i j)
    have hd (j : ι) (_ : j ∈ Finset.univ) : DifferentiableAt ℝ (F j) x :=
      (contDiffAt_dzbar j (hM i j) (m := 1) (by decide)).differentiableAt one_ne_zero
    have he : (fun y => ∑ j, F j y) =ᶠ[𝓝 x] fun _ => 0 := hrow.mono fun _ h => h i
    change ∑ j, dz i (F j) x = 0
    rw [← dz_sum i hd, dz_congr i he, dz_const]
  have h₁ : (∑ i, ∑ j, dd i j (fun y => M y i j) x * ψ x) = 0 := by
    simp only [← Finset.sum_mul, hz, zero_mul, Finset.sum_const_zero]
  have h₂ : (∑ i, ∑ j, dzbar j (fun y => M y i j) x * dz i ψ x) = 0 := by
    simp only [← Finset.sum_mul, hrow.self_of_nhds, zero_mul, Finset.sum_const_zero]
  have h₃ : (∑ i, ∑ j, dz i (fun y => M y i j) x * dzbar j ψ x) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
  have hp (i j : ι) := dd_mul i j (hM i j) hψ
  simp only [hp, Finset.sum_add_distrib, h₁, h₂, h₃, zero_add]

theorem sum_dd_mul (ho : IsOpen U)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun y => M y i j) U)
    (hcol : ∀ x ∈ U, ∀ j, ∑ i, dz i (fun y => M y i j) x = 0)
    (hrow : ∀ x ∈ U, ∀ i, ∑ j, dzbar j (fun y => M y i j) x = 0)
    (hψ : ContDiffOn ℝ ∞ ψ U) (x : ι → ℂ) (hx : x ∈ U) :
    (∑ i, ∑ j, dd i j (fun y => M y i j * ψ y) x) =
      ∑ i, ∑ j, M x i j * dd i j ψ x :=
  sum_dd_mul_at (M := M) (fun i j => ((hM i j).contDiffAt (ho.mem_nhds hx)).of_le (by simp))
    (hcol x hx) ((ho.eventually_mem hx).mono hrow)
    ((hψ.contDiffAt (ho.mem_nhds hx)).of_le (by simp))

end UniformSkoda.Integration
