module

public import UniformSkoda.Intrinsic.Potential
public import UniformSkoda.Paper.Scaling
import UniformSkoda.Forms.FSPositive
import UniformSkoda.TransportPsh

/-!
# Varying the coefficient of the local weight on an original complex fibre

In Li §1 and §3.2 the holomorphic change of parameter affects the
coefficient of the Fubini–Study potential. The point of the curve and
the intrinsic disc tests are fixed while this coefficient varies.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured.ComplexFibre

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {d : ℕ}
    (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π)

/-- Normalized singular potentials with local correction given by a
fixed real multiple of the Fubini–Study weight. -/
@[expose] def ScaledNormalized (m : ℕ) (b : ℝ) (u : ComplexFibre π q → EReal) : Prop :=
  UpperSemicontinuous u ∧ sSup (range u) = 0 ∧
    ∀ U : Set ℂ, IsOpen U → ∀ x : ℂ → ComplexFibre π q, HolomorphicOn x U →
      ∀ i, (∀ z ∈ U, toProjective e he (x z) ∈ patch i) →
        CircleSubmeanOn (fun z => u (x z) +
          ((b * fsPotential m (lift i (toProjective e he (x z))) : ℝ) : EReal)) U

variable {e he} {m : ℕ} {b : ℝ} {t : ℂ} {u : ComplexFibre π q → EReal} {v : Point d → EReal}

/-- The coefficient in Li (1) is the reciprocal logarithmic length. -/
theorem normalized_iff_scaled :
    Normalized e he m t u ↔ ScaledNormalized e he m (logLength t)⁻¹ u := by
  simp only [Normalized, ScaledNormalized, inv_mul_eq_div]

theorem ScaledNormalized.nonpos (hu : ScaledNormalized e he m b u) (x : ComplexFibre π q) :
    u x ≤ 0 :=
  (le_sSup (mem_range_self x (f := u))).trans_eq hu.2.1

/-- Positive rescaling is also valid on discs contained in the pole set. -/
theorem ScaledNormalized.scale (hu : ScaledNormalized e he m b u) {r : ℝ} (hr : 0 < r) :
    ScaledNormalized e he m (r * b) (fun x => (r : EReal) * u x) := by
  refine ⟨upperSemicontinuousOn_univ_iff.mp
    (upperSemicontinuousOn_pos_mul (upperSemicontinuousOn_univ_iff.mpr hu.1) hr), ?_, ?_⟩
  · have hs : sSup (u '' univ) = 0 := by rw [image_univ, hu.2.1]
    simpa only [image_univ] using sSup_pos_mul_zero hs hr
  · intro U hU x hx i hi
    simpa only [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hr.le)
      (EReal.coe_ne_top _), ← EReal.coe_mul, mul_assoc] using (hu.2.2 U hU x hx i hi).pos_mul hr

/- The parameter in the two disc tests occurs only through the real
coefficient. Express it as an inverse logarithm to reuse their comparison.
This auxiliary scalar does not enter the geometric fibre or its map. -/
private theorem exists_inverse_logLength (b : ℝ) : ∃ z : ℂ, (logLength z)⁻¹ = b := by
  refine ⟨(Real.exp (-b⁻¹) : ℂ), ?_⟩
  rw [logLength, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.log_exp, neg_neg, inv_inv]

theorem ScaledNormalized.nonempty (hu : ScaledNormalized e he m b u) :
    Nonempty (ComplexFibre π q) := by
  obtain ⟨z, rfl⟩ := exists_inverse_logLength b
  exact (normalized_iff_scaled.mpr hu).nonempty

/-- For a positive coefficient and logarithmic length, dividing the
potential by their product returns the normalization used in (1). -/
theorem ScaledNormalized.normalized (hu : ScaledNormalized e he m b u) (hb : 0 < b)
    (ht : 0 < logLength t) :
    Normalized e he m t (fun x => (((b * logLength t)⁻¹ : ℝ) : EReal) * u x) := by
  have hw := hu.scale (inv_pos.mpr (mul_pos hb ht))
  have heq : (b * logLength t)⁻¹ * b = (logLength t)⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
  exact normalized_iff_scaled.mpr (heq ▸ hw)

variable (e he)

/-- Pulling back a scaled potential from the projective image to the
original fibre preserves the disc tests. -/
theorem scaledNormalized_of_projective
    (hv : Projective.ScaledNormalized (projectiveFibre π e q) m b v) :
    ScaledNormalized (q := q) e he m b (v ∘ toProjective e he) := by
  obtain ⟨z, rfl⟩ := exists_inverse_logLength b
  exact normalized_iff_scaled.mp
    (normalized_of_projective e he (Projective.normalized_iff_scaled.mpr hv))

theorem scaledNormalized_zero [Nonempty (ComplexFibre π q)] (hm : 0 < m) (hb : 0 ≤ b) :
    ScaledNormalized (q := q) e he m b (fun _ => 0) := by
  apply scaledNormalized_of_projective (v := fun _ => 0)
  apply Projective.scaledNormalized_zero _ hm hb
  rw [← range_toProjective e he]
  exact range_nonempty _

variable [IsPreimmersion e]

/-- The comparison with the projective image holds for every fixed
coefficient, with no change of the complex point of the base. -/
theorem scaledNormalized_iff_projective :
    ScaledNormalized (q := q) e he m b (v ∘ toProjective e he) ↔
      Projective.ScaledNormalized (projectiveFibre π e q) m b v := by
  obtain ⟨z, rfl⟩ := exists_inverse_logLength b
  rw [← normalized_iff_scaled, ← Projective.normalized_iff_scaled]
  exact normalized_iff_projective e he

variable {e he}

/-- An extension to the ambient projective space at the same coefficient.
The tests on the image impose no condition on the values elsewhere. -/
theorem ScaledNormalized.exists_extension (hu : ScaledNormalized e he m b u) :
    ∃ v : Point d → EReal, Projective.ScaledNormalized (projectiveFibre π e q) m b v ∧
      v ∘ toProjective e he = u := by
  obtain ⟨z, rfl⟩ := exists_inverse_logLength b
  obtain ⟨v, hv, heq⟩ := (normalized_iff_scaled.mpr hu).exists_extension
  exact ⟨v, Projective.normalized_iff_scaled.mp hv, heq⟩

end UniformSkoda.Punctured.ComplexFibre
