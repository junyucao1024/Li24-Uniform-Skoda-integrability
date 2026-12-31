module

public import UniformSkoda.Integration.CofactorDet
import Mathlib.Tactic

/-!
# The divergence identities for a Kähler cofactor matrix

Li §2.3, Proposition 2.4. After replacing row `i` and differentiating
row `k`, exchanging the roles of the rows preserves the differentiated
entries by closedness and changes the sign of the determinant.
-/

public section
noncomputable section

open Filter Set Matrix
open scoped ContDiff Topology

namespace UniformSkoda.Integration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {U : Set (ι → ℂ)} {x : ι → ℂ}
  {H : (ι → ℂ) → Matrix ι ι ℂ}

/-- A pointwise identity. The proof also applies at singular matrices. -/
theorem sum_dz_adjugate_at (hH : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x)
    (hK : ∀ i k j, dz i (fun y => H y k j) x = dz j (fun y => H y k i) x) (j : ι) :
    ∑ i, dz i (fun y => (H y).adjugate i j) x = 0 := by
  let B := fun (i : ι) y => (H y)ᵀ.updateRow i (axis j)
  let A := fun i k => (B i x).updateRow k (fun l => dz i (fun y => B i y k l) x)
  have hb (i k l : ι) : DifferentiableAt ℝ (fun y => B i y k l) x := by
    by_cases hk : k = i
    · simp only [B, updateRow_apply, hk, ↓reduceIte]
      exact differentiableAt_const _
    · simp only [B, updateRow_apply, hk, ↓reduceIte, transpose_apply]
      exact hH l k
  have hd (i : ι) : (A i i).det = 0 := by
    apply det_eq_zero_of_row_eq_zero i
    intro l
    simp [A, B, updateRow_apply]
  have hswap (i k : ι) (hik : i ≠ k) :
      A i k = (A k i).submatrix (Equiv.swap i k) id := by
    ext r l
    by_cases hi : r = i
    · subst r
      simp [A, B, updateRow_apply, hik, Ne.symm hik]
    by_cases hk : r = k
    · subst r
      simpa [A, B, updateRow_apply, hik, Ne.symm hik] using hK i l k
    · simp [A, B, updateRow_apply, hi, hk, Equiv.swap_apply_of_ne_of_ne hi hk]
  have hneg (i k : ι) : -(A i k).det = (A k i).det := by
    by_cases hik : i = k
    · subst k
      simp [hd]
    rw [hswap i k hik, det_permute, Equiv.Perm.sign_swap hik]
    simp
  calc
    _ = ∑ i, ∑ k, (A i k).det := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [adjugate_entry_eq]
      exact dz_det (H := B i) (hb i) i
    _ = 0 := by
      apply neg_eq_self.mp
      simp only [← Finset.sum_neg_distrib, hneg]
      exact Finset.sum_comm

/-- Column divergence for a smooth Kähler matrix. -/
theorem sum_dz_adjugate (ho : IsOpen U)
    (hH : ∀ i j, ContDiffOn ℝ ∞ (fun y => H y i j) U)
    (hK : ∀ x ∈ U, ∀ i k j, dz i (fun y => H y k j) x = dz j (fun y => H y k i) x)
    (x : ι → ℂ) (hx : x ∈ U) (j : ι) :
    ∑ i, dz i (fun y => (H y).adjugate i j) x = 0 :=
  sum_dz_adjugate_at (H := H) (fun i j =>
    ((hH i j).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)) (hK x hx) j

/-- Row divergence follows by Hermitian symmetry on a neighborhood. -/
theorem sum_dzbar_adjugate (ho : IsOpen U)
    (hH : ∀ i j, ContDiffOn ℝ ∞ (fun y => H y i j) U)
    (hK : ∀ x ∈ U, ∀ i k j, dz i (fun y => H y k j) x = dz j (fun y => H y k i) x)
    (hHerm : ∀ x ∈ U, (H x).IsHermitian) (x : ι → ℂ) (hx : x ∈ U) (i : ι) :
    ∑ j, dzbar j (fun y => (H y).adjugate i j) x = 0 := by
  have hs (j : ι) : (fun y => (H y).adjugate i j) =ᶠ[𝓝 x]
      fun y => star ((H y).adjugate j i) :=
    (ho.eventually_mem hx).mono fun y hy => ((hHerm y hy).adjugate.apply i j).symm
  calc
    _ = ∑ j, star (dz j (fun y => (H y).adjugate j i) x) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [dzbar_congr j (hs j)]
      exact dzbar_star j (fun y => (H y).adjugate j i) x
    _ = 0 := by
      rw [← star_sum, sum_dz_adjugate ho hH hK x hx i, star_zero]

end UniformSkoda.Integration
