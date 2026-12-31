module

public import UniformSkoda.PowerCoordinates
public import UniformSkoda.WeightedCoefficient
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.Complex

/-!
# Jacobians and canonical orders for the local power map

Li, §3.2. We compute the full complex Jacobian and the independent
complex and real Jacobians of the local covering. Pulling back a
meromorphic top form of order `nᵢ` by `yᵢ = zᵢ ^ eᵢ` changes this order
to `eᵢ(nᵢ + 1) - 1`. All the nonzero constant factors are retained.
-/

public section

noncomputable section

open Set Metric MeasureTheory

namespace UniformSkoda

variable {p q : ℕ}

/-- The independent Cartesian coordinates of the power map. -/
@[expose] def independentPowers (e : Option (Fin p) → ℕ) (z : LogSpace p q) : LogSpace p q :=
  (fun i => z.1 i ^ e (some i), z.2)

@[fun_prop] theorem differentiable_independentPowers (e : Option (Fin p) → ℕ) :
    Differentiable ℂ (independentPowers (q := q) e) := by
  unfold independentPowers
  fun_prop

@[fun_prop] theorem continuous_independentPowers (e : Option (Fin p) → ℕ) :
    Continuous (independentPowers (q := q) e) :=
  (differentiable_independentPowers e).continuous

section Blocks

variable {I : Type*} [Fintype I]

open ContinuousLinearMap in
private def powerBlocks (e : I → ℕ) (x : I → ℂ) : (I → ℂ) →L[ℂ] (I → ℂ) :=
  pi fun i => (toSpanSingleton ℂ ((e i : ℂ) * x i ^ (e i - 1))).comp (proj i)

private theorem hasFDerivAt_powerBlocks (e : I → ℕ) (x : I → ℂ) :
    HasFDerivAt (fun y i => y i ^ e i) (powerBlocks e x) x := by
  rw [powerBlocks, hasFDerivAt_pi]
  exact fun i => (hasDerivAt_pow _ _).hasFDerivAt.comp _ (hasFDerivAt_apply i _)

private theorem det_power_prod (e : I → ℕ) (w : (I → ℂ) × (Fin q → ℂ)) :
    (fderiv ℂ (fun z : (I → ℂ) × (Fin q → ℂ) => (fun i => z.1 i ^ e i, z.2)) w).det =
      ∏ i, (e i : ℂ) * w.1 i ^ (e i - 1) := by
  let L := (powerBlocks e w.1).prodMap (ContinuousLinearMap.id ℂ (Fin q → ℂ))
  have hL : HasFDerivAt (fun z : (I → ℂ) × (Fin q → ℂ) =>
      (fun i => z.1 i ^ e i, z.2)) L w :=
    (hasFDerivAt_powerBlocks e w.1).prodMap w (hasFDerivAt_id _)
  have hd : L.det = (powerBlocks e w.1).det * LinearMap.det
      (LinearMap.id : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ)) :=
    LinearMap.det_prodMap (powerBlocks e w.1).toLinearMap LinearMap.id
  rw [hL.fderiv, hd, LinearMap.det_id, mul_one, powerBlocks, ContinuousLinearMap.det_pi]
  simp only [ContinuousLinearMap.det_toSpanSingleton]

end Blocks

theorem det_powerCoordinates (e : Option (Fin p) → ℕ) (w : Ambient p q) :
    (fderiv ℂ (powerCoordinates e) w).det = ∏ i, (e i : ℂ) * w.1 i ^ (e i - 1) :=
  det_power_prod e w

theorem det_independentPowers (e : Option (Fin p) → ℕ) (z : LogSpace p q) :
    (fderiv ℂ (independentPowers e) z).det =
      ∏ j, (e (some j) : ℂ) * z.1 j ^ (e (some j) - 1) :=
  det_power_prod (fun j => e (some j)) z

/-- The real volume change in the fibre variables is the squared norm
of the independent complex determinant. -/
theorem real_det_independentPowers (e : Option (Fin p) → ℕ) (z : LogSpace p q) :
    (fderiv ℝ (independentPowers e) z).det = ‖(fderiv ℂ (independentPowers e) z).det‖ ^ 2 := by
  rw [((differentiable_independentPowers e z).hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq]

/-- In the full determinant the dependent factor occurs exactly once. -/
theorem det_powerCoordinates_cartesianFibre (e : Option (Fin p) → ℕ) (s : ℂ)
    (z : LogSpace p q) :
    (fderiv ℂ (powerCoordinates e) (cartesianFibre s z)).det =
      (e none : ℂ) * (cartesianFibre s z).1 none ^ (e none - 1) *
        (fderiv ℂ (independentPowers e) z).det := by
  rw [det_powerCoordinates, Fintype.prod_option, det_independentPowers]
  rfl

/-- Pullback of the top form in the ambient coordinates. -/
@[expose] def pullbackCoefficient (e : Option (Fin p) → ℕ) (g : Ambient p q → ℂ)
    (w : Ambient p q) : ℂ :=
  g (powerCoordinates e w) * (fderiv ℂ (powerCoordinates e) w).det

/-- The order includes the ramification term from the full Jacobian. -/
@[expose] def pullbackOrders (e : Option (Fin p) → ℕ) (n : Option (Fin p) → ℤ)
    (i : Option (Fin p)) : ℤ := (e i : ℤ) * (n i + 1) - 1

variable {e : Option (Fin p) → ℕ} {g φ : Ambient p q → ℂ} {n : Option (Fin p) → ℤ}

theorem HasOrders.pullback (hg : HasOrders g φ n) (he : ∀ i, 0 < e i) :
    HasOrders (pullbackCoefficient e g)
      (fun w => φ (powerCoordinates e w) * ∏ i, (e i : ℂ)) (pullbackOrders e n) := by
  intro w hw hn
  have hn' (i) : (powerCoordinates e w).1 i ≠ 0 := pow_ne_zero _ (hn i)
  have hprod : (∏ i, (powerCoordinates e w).1 i ^ n i) * (∏ i, w.1 i ^ (e i - 1)) =
      ∏ i, w.1 i ^ pullbackOrders e n i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (w.1 i ^ e i) ^ n i * w.1 i ^ (e i - 1) = _
    rw [← zpow_natCast (w.1 i) (e i), ← zpow_mul, ← zpow_natCast (w.1 i) (e i - 1),
      ← zpow_add₀ (hn i), Nat.cast_sub (he i), Nat.cast_one, pullbackOrders]
    congr 1
    ring
  dsimp only
  rw [pullbackCoefficient, hg _ (mapsTo_powerCoordinates_ball he hw) hn',
    det_powerCoordinates, Finset.prod_mul_distrib, ← hprod]
  ac_rfl

/-- The new unit is continuous and nonzero even on the ramification
locus. -/
theorem HasOrders.pullback_unit (hg : HasOrders g φ n) (he : ∀ i, 0 < e i)
    (hφ : ContinuousOn φ (ball 0 1)) (hφ0 : ∀ w ∈ ball 0 1, φ w ≠ 0) :
    ∃ ψ : Ambient p q → ℂ, ContinuousOn ψ (ball 0 1) ∧
      (∀ w ∈ ball 0 1, ψ w ≠ 0) ∧ HasOrders (pullbackCoefficient e g) ψ (pullbackOrders e n) := by
  refine ⟨_, ?_, ?_, hg.pullback he⟩
  · exact (hφ.comp (continuous_powerCoordinates e).continuousOn
      (mapsTo_powerCoordinates_ball he)).mul continuousOn_const
  · intro w hw
    exact mul_ne_zero (hφ0 _ (mapsTo_powerCoordinates_ball he hw))
      (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (he i).ne')

end UniformSkoda
