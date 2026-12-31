module

public import UniformSkoda.Model

/-!
# Comparing Fubini–Study potentials through sections

Li, §3.2, first paragraph. In a common local frame, write each family of
sections as linear combinations of the other with poles of bounded order
in the base parameter. Cauchy–Schwarz then bounds the absolute difference
of the unscaled potentials by a fixed multiple of the base logarithm.
All coefficients may vary with both the fibre point and the parameter.
Tensor powers put the two families in the same power of the line bundle.
-/

public section
noncomputable section
open Set

namespace UniformSkoda

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Squared Euclidean length of a tuple of section values. -/
@[expose] def sectionMass (v : I → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- Fubini–Study potential in a local frame for the polarization. The
sections belong to the `m`-th power of the line bundle. -/
@[expose] def fsPotential (m : ℕ) (v : I → ℂ) : ℝ :=
  Real.log (sectionMass v) / m

theorem sectionMass_pos {v : I → ℂ} (hv : v ≠ 0) : 0 < sectionMass v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩

theorem continuousOn_fsPotential {X : Type*} [TopologicalSpace X] {S : Set X}
    {v : X → I → ℂ} (hv : ContinuousOn v S) (hn : ∀ x ∈ S, v x ≠ 0) (m : ℕ) :
    ContinuousOn (fun x => fsPotential m (v x)) S := by
  have hc : ContinuousOn (fun x => sectionMass (v x)) S := by
    unfold sectionMass
    fun_prop
  exact (hc.log fun x hx => (sectionMass_pos (hn x hx)).ne').div_const _

/-- Changing frames adds the logarithm of a scalar. -/
theorem fsPotential_smul {a : ℂ} (ha : a ≠ 0) {v : I → ℂ} (hv : v ≠ 0) (m : ℕ) :
    fsPotential m (a • v) = fsPotential m v + 2 * Real.log ‖a‖ / m := by
  have he : sectionMass (a • v) = ‖a‖ ^ 2 * sectionMass v := by
    simp [sectionMass, mul_pow, Finset.mul_sum]
  rw [fsPotential, fsPotential, he,
    Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr ha)) (sectionMass_pos hv).ne',
    Real.log_pow, Nat.cast_ofNat, add_div, add_comm]

/-- All products of `d` section values, retaining ordered indices. -/
@[expose] def sectionPower (d : ℕ) (v : I → ℂ) : (Fin d → I) → ℂ :=
  fun f => ∏ k, v (f k)

theorem sectionMass_power (d : ℕ) (v : I → ℂ) :
    sectionMass (sectionPower d v) = sectionMass v ^ d := by
  have he := Fintype.prod_sum (κ := fun _ : Fin d => I) (fun _ i => ‖v i‖ ^ 2)
  simpa only [sectionMass, sectionPower, norm_prod, ← Finset.prod_pow,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] using he.symm

omit [Fintype I] in
theorem sectionPower_ne_zero {v : I → ℂ} (hv : v ≠ 0) (d : ℕ) :
    sectionPower d v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Function.ne_iff.mpr
    ⟨fun _ => i, Finset.prod_ne_zero_iff.mpr fun _ _ => hi⟩

theorem fsPotential_power {d : ℕ} (hd : 0 < d) (m : ℕ) (v : I → ℂ) :
    fsPotential (d * m) (sectionPower d v) = fsPotential m v := by
  rw [fsPotential, fsPotential, sectionMass_power, Real.log_pow, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hd.ne')]

/-- After multiplication by the `N`-th power of the base parameter, each
section value in `v` is a linear combination of the values in `w` with
coefficients of modulus at most `B`. -/
@[expose] def SectionExpansion (t : ℂ) (N : ℕ) (B : ℝ) (v : I → ℂ) (w : J → ℂ) : Prop :=
  ∃ a : I → J → ℂ, (∀ i j, ‖a i j‖ ≤ B) ∧ ∀ i, t ^ N * v i = ∑ j, a i j * w j

private def sectionFactor (I J : Type*) [Fintype I] [Fintype J] (B : ℝ) : ℝ :=
  (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * B ^ 2 + 1

private theorem one_le_sectionFactor (I J : Type*) [Fintype I] [Fintype J] (B : ℝ) :
    1 ≤ sectionFactor I J B :=
  le_add_of_nonneg_left (by positivity)

variable {t : ℂ} {N m n : ℕ} {B : ℝ} {v : I → ℂ} {w : J → ℂ}

private theorem SectionExpansion.mass_le (h : SectionExpansion t N B v w) :
    ‖t‖ ^ (2 * N) * sectionMass v ≤ sectionFactor I J B * sectionMass w := by
  obtain ⟨a, ha, he⟩ := h
  have hw : 0 ≤ sectionMass w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow (i : I) : ‖t‖ ^ (2*N) * ‖v i‖ ^ 2 ≤
      ((Fintype.card J : ℝ) * B ^ 2) * sectionMass w := by
    rw [Nat.mul_comm 2 N, pow_mul, ← mul_pow, ← norm_pow, ← norm_mul, he]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    simp_rw [norm_mul]
    apply (Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖a i j‖) (fun j => ‖w j‖)).trans
    refine mul_le_mul_of_nonneg_right ?_ hw
    simpa only [Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun j => ‖a i j‖ ^ 2) (B ^ 2)
        (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (ha i j) 2)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, ← mul_assoc] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hw)

private theorem SectionExpansion.log_le (h : SectionExpansion t N B v w) (ht : t ≠ 0)
    (hv : v ≠ 0) (hw : w ≠ 0) (hL : 1 ≤ logLength t) :
    Real.log (sectionMass v) - Real.log (sectionMass w) ≤
      (Real.log (sectionFactor I J B) + 2 * N) * logLength t := by
  have hc := one_le_sectionFactor I J B
  have hp := pow_pos (norm_pos_iff.mpr ht) (2 * N)
  have hlog := Real.log_le_log (mul_pos hp (sectionMass_pos hv)) h.mass_le
  rw [Real.log_mul hp.ne' (sectionMass_pos hv).ne',
    Real.log_mul (zero_lt_one.trans_le hc).ne' (sectionMass_pos hw).ne',
    Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  have h' := mul_le_mul_of_nonneg_left hL (Real.log_nonneg hc)
  unfold logLength at *
  linarith

/-- The mutual pole-order hypotheses, after raising to a common tensor
power when the two choices use distinct powers of the polarization. -/
@[expose] def SectionComparison (t : ℂ) (N : ℕ) (B : ℝ) (m n : ℕ)
    (v : I → ℂ) (w : J → ℂ) : Prop :=
  SectionExpansion t N B (sectionPower n v) (sectionPower m w) ∧
    SectionExpansion t N B (sectionPower m w) (sectionPower n v)

/-- The loss in the Fubini–Study potential is at most linear in the base
logarithm. The constant precedes the fibre parameter and all section values. -/
theorem fsPotential_comparison (I J : Type*) [Fintype I] [Fintype J]
    (N : ℕ) (B : ℝ) (hm : 0 < m) (hn : 0 < n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℂ, t ≠ 0 → 1 ≤ logLength t →
      ∀ (v : I → ℂ) (w : J → ℂ), v ≠ 0 → w ≠ 0 → SectionComparison t N B m n v w →
        |fsPotential m v - fsPotential n w| ≤ K * logLength t := by
  let D := sectionFactor (Fin n → I) (Fin m → J) B
  have hd : 0 ≤ Real.log D := Real.log_nonneg (one_le_sectionFactor _ _ _)
  refine ⟨(Real.log D + 2 * N) / ((n : ℝ) * m), by positivity, ?_⟩
  rintro t ht hL v w hv hw ⟨hvw, hwv⟩
  have h₁ := hvw.log_le ht (sectionPower_ne_zero hv n) (sectionPower_ne_zero hw m) hL
  have h₂ := hwv.log_le ht (sectionPower_ne_zero hw m) (sectionPower_ne_zero hv n) hL
  have he : sectionFactor (Fin m → J) (Fin n → I) B = D := by
    unfold D sectionFactor
    rw [mul_comm (Fintype.card (Fin m → J) : ℝ) _]
  rw [he] at h₂
  rw [← fsPotential_power hn m v, ← fsPotential_power hm n w, Nat.mul_comm m n,
    fsPotential, fsPotential, ← sub_div, abs_div, Nat.cast_mul,
    abs_of_pos (by positivity : 0 < (n : ℝ) * m),
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact abs_le.mpr ⟨by linarith, h₁⟩

end UniformSkoda
