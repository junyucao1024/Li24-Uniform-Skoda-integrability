module

public import UniformSkoda.MongeAmpere.Local
public import UniformSkoda.WeightedFlatten
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

/-!
# Complex Euclidean volume in Cartesian coordinates

Separate real and imaginary parts by a real linear isometry. This allows
one to apply the real volume-preserving comparison to each factor.
-/

public section
noncomputable section

open MeasureTheory WithLp

namespace UniformSkoda.MongeAmpere

@[expose] def cart (n : ℕ) : Space n ≃L[ℂ] (Fin n → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)

variable (n : ℕ)

private abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def split : Space n ≃ₗᵢ[ℝ] WithLp 2 (R n × R n) where
  toFun z := toLp 2 (toLp 2 (fun i => (z i).re), toLp 2 (fun i => (z i).im))
  invFun v := toLp 2 fun i => Complex.measurableEquivRealProd.symm (v.fst i, v.snd i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a v := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> ext i <;> simp
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_re (z i))).symm

/-- Changing from the Euclidean to the supremum norm preserves the
canonical Lebesgue measure, with no dimension-dependent scalar. -/
theorem volume_preserving_cart : MeasurePreserving (cart n) := by
  have h₁ := (split n).measurePreserving
  have h₂ := WithLp.volume_preserving_ofLp (R n) (R n)
  have h₃ := PiLp.volume_preserving_ofLp (Fin n)
  have h₄ := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm
  have h₅ : MeasurePreserving (fun (v : Fin n → ℝ × ℝ) i =>
      Complex.measurableEquivRealProd.symm (v i)) :=
    volume_preserving_pi (fun _ => Complex.volume_preserving_equiv_real_prod.symm)
  exact h₅.comp (h₄.comp ((h₃.prod h₃).comp (h₂.comp h₁)))

variable {n : ℕ}

/-- Euclidean coordinates for the independent variables. -/
@[expose] def independent {p q : ℕ} (h : p + q = n) : Space n ≃L[ℂ] LogSpace p q :=
  (cart n).trans (flatten h).symm

theorem measure_independent {p q : ℕ} (h : p + q = n) : MeasurePreserving (independent h) :=
  (measurePreserving_flatten_symm h).comp (volume_preserving_cart n)


end UniformSkoda.MongeAmpere
