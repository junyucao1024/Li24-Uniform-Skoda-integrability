module

public import UniformSkoda.Connected.Projection
public import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# A dense simple-root locus

An irreducible monic equation is separable over the fraction field.
The resultant with the derivative cuts out one principal open on
which the same holds after evaluation at complex points.
-/

public section
noncomputable section

open Polynomial

namespace UniformSkoda.Connected

variable {ι : Type} {P : Polynomial (MvPolynomial ι ℂ)}

private theorem map_resultant {K : Type} [Field K] [CharZero K]
    (h : P.Monic) (f : MvPolynomial ι ℂ →+* K) :
    f (P.resultant P.derivative P.natDegree (P.natDegree - 1)) =
      (P.map f).resultant (P.map f).derivative := by
  rw [← resultant_map_map, natDegree_derivative, h.natDegree_map, derivative_map]

/-- The omitted hypersurface can be chosen before any selection of roots. -/
theorem exists_simple_open (h : P.Monic) (hi : Irreducible P) :
    ∃ D : MvPolynomial ι ℂ, D ≠ 0 ∧
      ∀ x, MvPolynomial.eval x D ≠ 0 → (specialize P x).Separable := by
  let D := P.resultant P.derivative P.natDegree (P.natDegree - 1)
  refine ⟨D, ?_, fun x hx => ?_⟩
  · let K := FractionRing (MvPolynomial ι ℂ)
    let f := algebraMap (MvPolynomial ι ℂ) K
    have hi' : Irreducible (P.map f) :=
      (h.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hi
    have hn : f D ≠ 0 := by
      rw [show f D = _ from map_resultant h f]
      exact resultant_ne_zero _ _ ((separable_def _).mp hi'.separable)
    exact fun he => hn (he ▸ map_zero f)
  · rw [show MvPolynomial.eval x D = _ from map_resultant h (MvPolynomial.eval x)] at hx
    exact (separable_def _).mpr <| (isUnit_resultant_iff_isCoprime (monic_specialize h x)).mp
      (isUnit_iff_ne_zero.mpr hx)

end UniformSkoda.Connected
