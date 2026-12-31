module

public import UniformSkoda.WeightedPowerJacobian

/-!
# Relative forms in a local power chart

Li, §3.2. Write `t = a ∏ yᵢ ^ mᵢ`, `τ = b ∏ zᵢ` and `yᵢ = zᵢ ^ eᵢ`,
with `eᵢ mᵢ = N` and `b ^ N = a`. The relative coefficient upstairs equals
the downstairs coefficient times the independent Jacobian and the base
derivative `N τ ^ (N - 1)`. Squaring gives the change of density, using
the real Jacobian in the independent Cartesian variables.
-/

public section

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace UniformSkoda

variable {p q : ℕ}

/-- The vertical derivative for the nonreduced local product. -/
@[expose] def weightedVerticalDerivative (a : ℂ) (m : Option (Fin p) → ℕ)
    (y : Ambient p q) : ℂ :=
  deriv (fun u : ℂ => a * ∏ i, (Function.update y.1 none u i) ^ m i) (y.1 none)

theorem weightedVerticalDerivative_eq (a : ℂ) (m : Option (Fin p) → ℕ) (y : Ambient p q) :
    weightedVerticalDerivative a m y =
      a * (((m none : ℂ) * y.1 none ^ (m none - 1)) * ∏ j, y.1 (some j) ^ m (some j)) := by
  simp only [weightedVerticalDerivative, Fintype.prod_option, Function.update_self,
    Function.update_of_ne (Option.some_ne_none _)]
  exact (((hasDerivAt_pow _ _).mul_const _).const_mul _).deriv

/-- The coefficient of the relative form in the original coordinates,
evaluated on any local sheet above the independent variables. -/
@[expose] def nonreducedCoefficient (a : ℂ) (m : Option (Fin p) → ℕ)
    (g : Ambient p q → ℂ) (y : Ambient p q) : ℂ :=
  g y / weightedVerticalDerivative a m y

private theorem pow_pred_mul {n : ℕ} (hn : 0 < n) (x : ℂ) :
    x ^ (n - 1) * x = x ^ n := by
  rw [← pow_succ, Nat.sub_add_cancel hn]

variable {e m : Option (Fin p) → ℕ} {N : ℕ} {a b τ : ℂ}

theorem weightedVerticalDerivative_mul (a : ℂ) (hm : 0 < m none) (y : Ambient p q) :
    weightedVerticalDerivative a m y * y.1 none = (m none : ℂ) * (a * ∏ i, y.1 i ^ m i) := by
  rw [weightedVerticalDerivative_eq, Fintype.prod_option, ← pow_pred_mul hm (y.1 none)]
  ac_rfl

theorem verticalDerivative_mul (b : ℂ) (w : Ambient p q) :
    verticalDerivative b w * w.1 none = b * ∏ i, w.1 i := by
  rw [verticalDerivative_eq, Fintype.prod_option]
  ac_rfl

/-- Chain rule in the dependent direction. -/
theorem weightedVerticalDerivative_chain (hN : 0 < N) (he : ∀ i, e i * m i = N)
    (hab : b ^ N = a) {w : Ambient p q} (hw : w.1 none ≠ 0) (hτ : b * ∏ i, w.1 i = τ) :
    weightedVerticalDerivative a m (powerCoordinates e w) *
      ((e none : ℂ) * w.1 none ^ (e none - 1)) =
      (N : ℂ) * τ ^ (N - 1) * verticalDerivative b w := by
  have hpos : 0 < e none * m none := (he none).symm ▸ hN
  have he0 := Nat.pos_of_mul_pos_right hpos
  have hm0 := Nat.pos_of_mul_pos_left hpos
  apply mul_right_cancel₀ hw
  calc
    _ = (e none : ℂ) * (weightedVerticalDerivative a m (powerCoordinates e w) *
        (powerCoordinates e w).1 none) := by
      simp only [powerCoordinates, mul_assoc, pow_pred_mul he0]
      ac_rfl
    _ = (N : ℂ) * τ ^ N := by
      rw [weightedVerticalDerivative_mul a hm0, powerCoordinates_equation he hab, hτ,
        ← mul_assoc, ← Nat.cast_mul, he]
    _ = _ := by
      rw [mul_assoc _ (verticalDerivative b w), verticalDerivative_mul, hτ, mul_assoc,
        pow_pred_mul hN]

theorem powerCoordinates_fibre {z : LogSpace p q} (hz : ∀ j, z.1 j ≠ 0)
    (hb : b ≠ 0) (he : ∀ i, e i * m i = N) (hab : b ^ N = a) (τ : ℂ) :
    a * (∏ i, (powerCoordinates e (cartesianFibre (τ / b) z)).1 i ^ m i) = τ ^ N := by
  rw [powerCoordinates_equation he hab, prod_cartesianFibre _ hz, mul_div_cancel₀ _ hb]

/-- Pulling back the relative coefficient retains the derivative of
the base change, constant on each fixed fibre. -/
theorem fibreCoefficient_pullback (hN : 0 < N) (he : ∀ i, e i * m i = N)
    (hab : b ^ N = a) (hb : b ≠ 0) (hτ : τ ≠ 0) (g : Ambient p q → ℂ)
    {z : LogSpace p q} (hz : ∀ j, z.1 j ≠ 0) :
    fibreCoefficient b (pullbackCoefficient e g) τ z =
      ((N : ℂ) * τ ^ (N - 1)) *
        nonreducedCoefficient a m g (powerCoordinates e (cartesianFibre (τ / b) z)) *
          (fderiv ℂ (independentPowers e) z).det := by
  let w := cartesianFibre (τ / b) z
  have hprod : b * ∏ i, w.1 i = τ := by
    rw [show (∏ i, w.1 i) = τ / b from prod_cartesianFibre _ hz, mul_div_cancel₀ _ hb]
  have hc := weightedVerticalDerivative_chain hN he hab
    (cartesianFibre_ne_zero (div_ne_zero hτ hb) hz none) hprod
  have hv : verticalDerivative b w ≠ 0 := verticalDerivative_ne_zero hb _ hz
  have hD : weightedVerticalDerivative a m (powerCoordinates e w) ≠ 0 :=
    left_ne_zero_of_mul (hc.symm ▸ mul_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero _ hτ)) hv)
  rw [fibreCoefficient, pullbackCoefficient, det_powerCoordinates_cartesianFibre,
    nonreducedCoefficient, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_div_iff hv hD]
  calc
    _ = g (powerCoordinates e w) * (fderiv ℂ (independentPowers e) z).det *
        (weightedVerticalDerivative a m (powerCoordinates e w) *
          ((e none : ℂ) * w.1 none ^ (e none - 1))) := by
      unfold w
      ac_rfl
    _ = _ := by rw [hc]; unfold w; ac_rfl

/-- The factor from `dt/dτ` is outside the change of real volume in the
independent coordinates. -/
theorem fibreDensity_pullback (hN : 0 < N) (he : ∀ i, e i * m i = N)
    (hab : b ^ N = a) (hb : b ≠ 0) (hτ : τ ≠ 0) (g : Ambient p q → ℂ)
    {z : LogSpace p q} (hz : ∀ j, z.1 j ≠ 0) :
    ENNReal.ofReal (‖fibreCoefficient b (pullbackCoefficient e g) τ z‖ ^ 2) =
      ENNReal.ofReal (‖(N : ℂ) * τ ^ (N - 1)‖ ^ 2) *
        (ENNReal.ofReal |(fderiv ℝ (independentPowers e) z).det| *
          ENNReal.ofReal (‖nonreducedCoefficient a m g
            (powerCoordinates e (cartesianFibre (τ / b) z))‖ ^ 2)) := by
  rw [fibreCoefficient_pullback hN he hab hb hτ g hz, real_det_independentPowers,
    abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
    norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [mul_assoc, mul_comm (ENNReal.ofReal (‖nonreducedCoefficient _ _ _ _‖ ^ 2))]

end UniformSkoda
