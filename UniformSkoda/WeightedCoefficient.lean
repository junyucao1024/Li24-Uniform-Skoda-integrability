module

public import UniformSkoda.PolarWeight
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The fibre coefficient of a meromorphic volume form

Li, §3.1. In a chart with equation `t = a z₀ ⋯ zₚ`, write the total form
as `g dz₀ ∧ ⋯ ∧ dzₙ`. The equation `Ω = dt ∧ Ωₜ` divides the coefficient
`g` by the derivative of the base parameter in the dependent coordinate.
We calculate this derivative and the squared norm after multiplying the
form by an arbitrary integral power of the base parameter. This gives
the logarithmic density in (4) for orders of either sign.
-/

public section

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace UniformSkoda

variable {p q : ℕ}

/-- The partial derivative of the product equation with respect to `z₀`. -/
@[expose] def verticalDerivative (a : ℂ) (w : Ambient p q) : ℂ :=
  deriv (fun y : ℂ => a * ∏ i, (Function.update w.1 none y) i) (w.1 none)

theorem verticalDerivative_eq (a : ℂ) (w : Ambient p q) :
    verticalDerivative a w = a * ∏ j, w.1 (some j) := by
  simp [verticalDerivative, Fintype.prod_option]

/-- In the independent Cartesian coordinates, the coefficient of the
relative form defined by `Ω = dt ∧ Ωₜ`. -/
@[expose] def fibreCoefficient (a : ℂ) (g : Ambient p q → ℂ) (t : ℂ)
    (z : LogSpace p q) : ℂ :=
  g (cartesianFibre (t / a) z) / verticalDerivative a (cartesianFibre (t / a) z)

theorem fibreCoefficient_eq (a : ℂ) (g : Ambient p q → ℂ) (t : ℂ)
    (z : LogSpace p q) :
    fibreCoefficient a g t z = g (cartesianFibre (t / a) z) / (a * ∏ j, z.1 j) := by
  rw [fibreCoefficient, verticalDerivative_eq]
  rfl

theorem verticalDerivative_ne_zero {a : ℂ} (ha : a ≠ 0) (s : ℂ) {z : LogSpace p q}
    (hz : ∀ j, z.1 j ≠ 0) : verticalDerivative a (cartesianFibre s z) ≠ 0 := by
  rw [verticalDerivative_eq]
  exact mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun j _ => hz j)

/-- The local divisor identity for the coefficient of a meromorphic top
form, on the complement of the central fibre. -/
@[expose] def HasOrders (g φ : Ambient p q → ℂ) (n : Option (Fin p) → ℤ) : Prop :=
  ∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) → g w = φ w * ∏ i, w.1 i ^ n i

/-- Multiplying by `t^(-k)` subtracts `k` from every component order. -/
theorem HasOrders.fibreCoefficient_shift {a t : ℂ} (ha : a ≠ 0) (ht : t ≠ 0)
    {g φ : Ambient p q → ℂ} {n : Option (Fin p) → ℤ} (hg : HasOrders g φ n)
    (k : ℤ) {z : LogSpace p q} (hz : ∀ j, z.1 j ≠ 0)
    (hw : cartesianFibre (t / a) z ∈ ball 0 1) :
    t ^ (-k) * fibreCoefficient a g t z =
      ((a ^ (-k) * φ (cartesianFibre (t / a) z) / a) *
        ∏ i, (cartesianFibre (t / a) z).1 i ^ (n i - k)) / ∏ j, z.1 j := by
  let w := cartesianFibre (t / a) z
  have hne := cartesianFibre_ne_zero (div_ne_zero ht ha) hz
  have he : a * (∏ i, w.1 i) = t := by
    rw [show (∏ i, w.1 i) = t / a from prod_cartesianFibre _ hz, mul_div_cancel₀ _ ha]
  have hprod : (∏ i, w.1 i ^ (n i - k)) =
      (∏ i, w.1 i ^ n i) * (∏ i, w.1 i) ^ (-k) := by
    rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact zpow_add₀ (hne i) (n i) (-k)
  have ht' : t ^ (-k) = a ^ (-k) * (∏ i, w.1 i) ^ (-k) := by
    rw [← mul_zpow, he]
  rw [fibreCoefficient_eq, hg _ hw hne, ht', hprod]
  simp only [div_eq_mul_inv, mul_inv]
  ac_rfl

theorem independentWeight_int (s : ℂ) (n : Option (Fin p) → ℤ) (z : LogSpace p q) :
    ENNReal.ofReal (‖∏ i, (cartesianFibre s z).1 i ^ n i‖ ^ 2) =
      independentWeight s (fun i => (n i : ℝ)) z := by
  rw [independentWeight, norm_prod, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_zpow, mul_comm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_mul_natCast (norm_nonneg _), Real.rpow_intCast]

theorem polarDensity_eq_inv {z : LogSpace p q} (hz : ∀ j, z.1 j ≠ 0) :
    polarDensity z = (ENNReal.ofReal (‖∏ j, z.1 j‖ ^ 2))⁻¹ := by
  rw [polarDensity, norm_prod, ← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => sq_nonneg _), ENNReal.prod_inv_distrib]
  · simp only [ENNReal.ofReal_pow (norm_nonneg _)]
  · intro i _ _ _ _
    exact Or.inl (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr (hz i)) _)).ne'

/-- Squaring the relative coefficient produces the two factors of (4)
and the squared norm of a unit independent of the fibre. -/
theorem HasOrders.density_shift {a t : ℂ} (ha : a ≠ 0) (ht : t ≠ 0)
    {g φ : Ambient p q → ℂ} {n : Option (Fin p) → ℤ} (hg : HasOrders g φ n)
    (k : ℤ) {z : LogSpace p q} (hz : ∀ j, z.1 j ≠ 0)
    (hw : cartesianFibre (t / a) z ∈ ball 0 1) :
    ENNReal.ofReal (‖t ^ (-k)‖ ^ 2) * ENNReal.ofReal (‖fibreCoefficient a g t z‖ ^ 2) =
      ENNReal.ofReal (‖a ^ (-k) * φ (cartesianFibre (t / a) z) / a‖ ^ 2) *
        independentWeight (t / a) (fun i => ((n i - k : ℤ) : ℝ)) z * polarDensity z := by
  have hpos := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr (fun j _ => hz j) :
    (∏ j, z.1 j) ≠ 0)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, ← norm_mul,
    hg.fibreCoefficient_shift ha ht k hz hw, norm_div, div_pow,
    ENNReal.ofReal_div_of_pos (pow_pos hpos _), norm_mul, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _), independentWeight_int, polarDensity_eq_inv hz,
    div_eq_mul_inv]

end UniformSkoda
