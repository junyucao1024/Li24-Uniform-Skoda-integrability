module

public import UniformSkoda.WeightedFactor
public import UniformSkoda.WeightedCoefficient

/-!
# Evaluating a unit on the punctured model in adapted coordinates

Li, §3.1. Evaluate the preceding algebraic factorization at complex points
of a chart. We allow the adapted coordinates to differ from the algebraic
equations of the components by arbitrary continuous units. The coefficient
can also have a unit factor coming from a change of frame of the canonical
bundle. This produces the local orders and a single nonvanishing function
on the whole chart.
-/

public section

noncomputable section

open Set Metric

namespace UniformSkoda

variable {R S I : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Evaluation on a complex point of a principal open set. Its assigned
value on the divisor plays no role. -/
@[expose] def localizedValue (t : R) [IsLocalization.Away t S] (v : S)
    (ev : R →+* ℂ) : ℂ := by
  classical
  exact if h : IsUnit (ev t) then IsLocalization.Away.lift t h v else 0

theorem localizedValue_eq {t : R} [IsLocalization.Away t S] (v : S)
    {ev : R →+* ℂ} (he : IsUnit (ev t)) :
    localizedValue t v ev = IsLocalization.Away.lift t he v := by
  rw [localizedValue, dite_eq_left he]

/-- Extract integral orders from a unit of the localization. A single
unit of the original ring works at every point off the divisor. -/
theorem localizedValue_monomial [IsDomain R] [Fintype I]
    {t : R} [IsLocalization.Away t S] {x : I → R} (hx : ∀ i, Prime (x i))
    {a : R} (ha : IsUnit a) (ht : t = a * ∏ i, x i) {v : S} (hv : IsUnit v) :
    ∃ (u : Rˣ) (n : I → ℤ), ∀ ev : R →+* ℂ, (∀ i, ev (x i) ≠ 0) →
      localizedValue t v ev = ev ↑u * ∏ i, ev (x i) ^ n i := by
  obtain ⟨N, b, k, h⟩ := factor_unit_away hx ha ht hv
  refine ⟨b / ha.unit ^ N, fun i => (k i : ℤ) - N, ?_⟩
  intro ev he
  have hne := (ha.map ev).ne_zero
  have het : IsUnit (ev t) := by
    rw [ht, map_mul, map_prod]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hne (Finset.prod_ne_zero_iff.mpr fun i _ => he i))
  have hf := congrArg (IsLocalization.Away.lift t het : S →+* ℂ) h
  rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
    map_mul, map_prod] at hf
  simp only [map_pow] at hf
  have hprod : (∏ i, ev (x i) ^ ((k i : ℤ) - N)) =
      (∏ i, ev (x i) ^ k i) / (∏ i, ev (x i)) ^ N := by
    simp_rw [fun i => zpow_sub₀ (he i) (k i) N, zpow_natCast, Finset.prod_div_distrib,
      Finset.prod_pow]
  have hu : ev (↑(b / ha.unit ^ N) : R) = ev ↑b / ev a ^ N := by
    apply (eq_div_iff (pow_ne_zero _ hne)).mpr
    rw [← map_pow, ← map_mul]
    congr 1
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, ha.unit_spec] using
      congrArg Units.val (div_mul_cancel b (ha.unit ^ N))
  rw [localizedValue_eq _ het, hu, hprod, ← mul_div_mul_comm]
  have heq : ev a ^ N * (∏ i, ev (x i)) ^ N = ev t ^ N := by
    rw [ht, map_mul, map_prod, mul_pow]
  rw [heq, eq_div_iff (pow_ne_zero _ het.ne_zero)]
  exact hf

variable {p q : ℕ}

/-- A change of frame contributes a single unit to the ambient
coefficient, leaving all the local orders unchanged. -/
theorem HasOrders.mul {g g' φ : Ambient p q → ℂ} {n : Option (Fin p) → ℤ}
    (hg : HasOrders g φ n) (δ : Ambient p q → ℂ)
    (he : ∀ w ∈ ball 0 1, (∀ i, w.1 i ≠ 0) → g' w = δ w * g w) :
    HasOrders g' (fun w => δ w * φ w) n := by
  intro w hw hn
  rw [he w hw hn, hg w hw hn, mul_assoc]

/-- The algebraic local coefficient of a trivialization on the punctured
model has the divisor expression of §3.1 in adapted coordinates. -/
theorem localizedValue_hasOrders [IsDomain R] {t : R} [IsLocalization.Away t S]
    {x : Option (Fin p) → R} (hx : ∀ i, Prime (x i))
    {a : R} (ha : IsUnit a) (ht : t = a * ∏ i, x i) {v : S} (hv : IsUnit v)
    (ev : Ambient p q → R →+* ℂ)
    (hc : ∀ b : R, ContinuousOn (fun w => ev w b) (ball 0 1))
    (η : Option (Fin p) → Ambient p q → ℂ)
    (hη : ∀ i, ContinuousOn (η i) (ball 0 1))
    (hne : ∀ i, ∀ w ∈ ball 0 1, η i w ≠ 0)
    (he : ∀ i, ∀ w ∈ ball 0 1, ev w (x i) = η i w * w.1 i) :
    ∃ (n : Option (Fin p) → ℤ) (φ : Ambient p q → ℂ),
      ContinuousOn φ (ball 0 1) ∧ (∀ w ∈ ball 0 1, φ w ≠ 0) ∧
        HasOrders (fun w => localizedValue t v (ev w)) φ n := by
  obtain ⟨u, n, hu⟩ := localizedValue_monomial hx ha ht hv
  refine ⟨n, fun w => ev w ↑u * ∏ i, η i w ^ n i, (hc _).mul ?_, ?_, ?_⟩
  · exact continuousOn_finsetProd _ fun i _ =>
      (hη i).zpow₀ _ fun w hw => Or.inl (hne i w hw)
  · intro w hw
    exact mul_ne_zero (u.isUnit.map (ev w)).ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hne i w hw))
  · intro w hw h
    have hv' (i : Option (Fin p)) : ev w (x i) ≠ 0 := by
      rw [he i w hw]
      exact mul_ne_zero (hne i w hw) (h i)
    dsimp only
    rw [hu (ev w) hv', mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [he i w hw, mul_zpow]

end UniformSkoda
