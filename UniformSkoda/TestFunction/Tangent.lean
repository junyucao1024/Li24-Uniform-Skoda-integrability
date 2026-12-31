module

public import UniformSkoda.LogDomain
public import UniformSkoda.TestFunction.Trace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# A tangent vector to a product fibre

Rescaling any one factor multiplies the base coordinate by the same
scalar. Subtracting two infinitesimal rescalings therefore gives a
tangent vector, even at a very deep scale, with an explicit norm bound.
-/

public section
noncomputable section

namespace UniformSkoda.TestFunction

variable {p q : ℕ} {x : Ambient p q} {a t : ℂ}

abbrev Branch (p : ℕ) := Option (Fin p)

/-- Local product map, with the fixed factor coming from rescaling the chart. -/
@[expose] def productMap (a : ℂ) (x : Ambient p q) : ℂ := a * ∏ i, x.1 i

/-- Tangent space of the fibre in an adapted chart. -/
@[expose] def tangent (a : ℂ) (x : Ambient p q) : Submodule ℂ (Ambient p q) :=
  LinearMap.ker (fderiv ℂ (productMap a) x).toLinearMap

theorem factor_ne_zero (ht : productMap a x ≠ 0) (i : Branch p) : x.1 i ≠ 0 :=
  Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) i (Finset.mem_univ i)

/-- The Euler vector field in the direction of one divisor. -/
@[expose] def euler (x : Ambient p q) (i : Branch p) : Ambient p q :=
  (fun j => if j = i then x.1 j else 0, 0)

theorem productMap_euler (a : ℂ) (x : Ambient p q) (i : Branch p) (s : ℂ) :
    productMap a (x + s • euler x i) = (1 + s) * productMap a x := by
  have h (j : Branch p) :
      (x + s • euler x i).1 j = (if j = i then 1 + s else 1) * x.1 j := by
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, euler, smul_eq_mul]
    split <;> ring
  simp only [productMap, h, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  ring

theorem fderiv_euler (a : ℂ) (x : Ambient p q) (i : Branch p) :
    fderiv ℂ (productMap a) x (euler x i) = productMap a x := by
  let l := fun s : ℂ => x + s • euler x i
  have h0 : l 0 = x := by simp [l]
  have hl : HasDerivAt l (euler x i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const (euler x i)).const_add x
  have h : DifferentiableAt ℂ (productMap (p := p) (q := q) a) (l 0) := by
    unfold productMap
    fun_prop
  have hd := h.hasFDerivAt.comp_hasDerivAt 0 hl
  have heq : productMap a ∘ l = fun s => (1 + s) * productMap a x :=
    funext (productMap_euler a x i)
  rw [heq, h0] at hd
  simpa using hd.unique (((hasDerivAt_id' (0 : ℂ)).const_add 1).mul_const (productMap a x))

theorem finrank_tangent (ht : productMap a x ≠ 0) :
    Module.finrank ℂ (tangent a x) = p + q := by
  let D := (fderiv ℂ (productMap a) x).toLinearMap
  have hD : D ≠ 0 := by
    intro h
    have h' : D (euler x none) = productMap a x := fderiv_euler _ _ _
    exact ht (by rw [← h', h]; rfl)
  have hn := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hD),
    finrank_top, Module.finrank_self, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_pi, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at hn
  change Module.finrank ℂ (LinearMap.ker D) = _
  omega

/-- Infinitesimal rescaling of two factors in opposite directions. -/
@[expose] def pairVector (x : Ambient p q) (i j : Branch p) : Ambient p q :=
  euler x i - euler x j

theorem pairVector_mem (a : ℂ) (x : Ambient p q) (i j : Branch p) :
    pairVector x i j ∈ tangent a x := by
  change fderiv ℂ (productMap a) x (euler x i - euler x j) = 0
  rw [map_sub, fderiv_euler, fderiv_euler, sub_self]

theorem pairVector_fst {i j : Branch p} (hij : i ≠ j) :
    (pairVector x i j).1 i = x.1 i := by
  simp [pairVector, euler, hij]

theorem norm_pairVector_le (x : Ambient p q) (i j : Branch p) :
    ‖pairVector x i j‖ ≤ max ‖x.1 i‖ ‖x.1 j‖ := by
  have hn : 0 ≤ max ‖x.1 i‖ ‖x.1 j‖ := (norm_nonneg _).trans (le_max_left _ _)
  rw [Prod.norm_def]
  apply max_le
  · rw [pi_norm_le_iff_of_nonneg hn]
    intro k
    simp only [pairVector, euler, Prod.fst_sub, Pi.sub_apply]
    split_ifs with h h' h'
    · simp
    · simp [h]
    · simp [h']
    · simp
  · simp [pairVector, euler]

end UniformSkoda.TestFunction
