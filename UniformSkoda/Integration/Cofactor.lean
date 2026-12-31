module

public import UniformSkoda.Integration.CofactorDivergence
public import UniformSkoda.Integration.CofactorProduct
public import UniformSkoda.Integration.DerivPotential
import Mathlib.Tactic

/-!
# Cofactors in the integration by parts of Proposition 2.4

Li §2.3. The formal adjoint of the cofactor contraction is the same
contraction. The pointwise identity here is valid for a twice continuously
differentiable test function. No positivity or invertibility is used.
-/

public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace UniformSkoda.Integration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {U : Set (ι → ℂ)} {x : ι → ℂ}
  {H : (ι → ℂ) → Matrix ι ι ℂ} {φ : (ι → ℂ) → ℝ} {ψ : (ι → ℂ) → ℂ}

theorem sum_dd_adjugate_mul_at (ho : IsOpen U)
    (hH : ∀ i j, ContDiffOn ℝ ∞ (fun y => H y i j) U)
    (hK : ∀ x ∈ U, ∀ i k j, dz i (fun y => H y k j) x = dz j (fun y => H y k i) x)
    (hHerm : ∀ x ∈ U, (H x).IsHermitian) (hψ : ContDiffAt ℝ 2 ψ x) (hx : x ∈ U) :
    (∑ i, ∑ j, dd i j (fun y => (H y).adjugate i j * ψ y) x) =
      ∑ i, ∑ j, (H x).adjugate i j * dd i j ψ x := by
  apply sum_dd_mul_at (M := fun y => (H y).adjugate) _ (sum_dz_adjugate ho hH hK x hx) _ hψ
  · intro i j
    exact ((contDiffOn_adjugate_entry hH i j).contDiffAt (ho.mem_nhds hx)).of_le (by simp)
  · exact (ho.eventually_mem hx).mono (sum_dzbar_adjugate ho hH hK hHerm)

theorem sum_dd_adjugate_mul (ho : IsOpen U)
    (hH : ∀ i j, ContDiffOn ℝ ∞ (fun y => H y i j) U)
    (hK : ∀ x ∈ U, ∀ i k j, dz i (fun y => H y k j) x = dz j (fun y => H y k i) x)
    (hHerm : ∀ x ∈ U, (H x).IsHermitian) (hψ : ContDiffOn ℝ ∞ ψ U)
    (x : ι → ℂ) (hx : x ∈ U) :
    (∑ i, ∑ j, dd i j (fun y => (H y).adjugate i j * ψ y) x) =
      ∑ i, ∑ j, (H x).adjugate i j * dd i j ψ x :=
  sum_dd_adjugate_mul_at ho hH hK hHerm ((hψ.contDiffAt (ho.mem_nhds hx)).of_le (by simp)) hx

/-- A smooth real local potential supplies all the required metric identities. -/
theorem sum_dd_adjugate_mul_of_potential (ho : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hH : ∀ x ∈ U, ∀ i j, H x j i = dd i j (fun y => (φ y : ℂ)) x / 4)
    (hψ : ContDiffAt ℝ 2 ψ x) (hx : x ∈ U) :
    (∑ i, ∑ j, dd i j (fun y => (H y).adjugate i j * ψ y) x) =
      ∑ i, ∑ j, (H x).adjugate i j * dd i j ψ x := by
  refine sum_dd_adjugate_mul_at ho (contDiffOn_entry_of_potential ho hφ hH)
    (kahler_of_potential ho hφ hH) ?_ hψ hx
  intro y hy
  exact isHermitian_of_potential ((hφ.contDiffAt (ho.mem_nhds hy)).of_le (by simp)) (hH y hy)

end UniformSkoda.Integration
