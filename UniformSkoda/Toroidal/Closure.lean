module

public import UniformSkoda.Toroidal.Integral

/-!
# From integral fractions to characters

Use the fraction field of the ring before normalization. The abstract
integral closure in this field is canonically equivalent to the algebra
of the saturated monoid.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open AddMonoidAlgebra

variable {r M : ℕ}

namespace Weight

variable (w : Weight r)

/-- The old coordinate functions on the cyclic base change. -/
@[expose] def original (M : ℕ) (i : Idx r) : w.RootRing M :=
  single ⟨w.old M i,w.raw_old M i⟩ 1

/-- The new base parameter. -/
@[expose] def tau (M : ℕ) : w.RootRing M :=
  single ⟨coord 0,w.raw_base M⟩ 1

theorem original_ne (i : Idx r) : w.original M i ≠ 0 :=
  single_ne_zero.mpr one_ne_zero

theorem relation : w.tau M ^ M = ∏ i, w.original M i ^ w.m i := by
  simp only [tau,original,single_pow,one_pow]
  rw [prod_single,Finset.prod_const_one]
  congr 1
  apply Subtype.ext
  rw [AddSubmonoid.coe_finsetSum]
  change M • coord 0 = ∑ i, w.m i • w.old M i
  simpa only [natCast_zsmul] using (w.ramification M).symm

variable [NeZero M]

/-- Normalization in the fraction field of the cyclic base change. -/
abbrev Closure (M : ℕ) := integralClosure (w.RootRing M) (FractionRing (w.RootRing M))

def normalization : w.Closure M ≃ₐ[w.RootRing M] w.NormalRing M :=
  letI := (w.integral_closure (M := M)).1
  letI := (w.integral_closure (M := M)).2
  let e := IsLocalization.algEquiv (nonZeroDivisors (w.RootRing M))
    (FractionRing (w.RootRing M)) (w.FieldOfFractions M)
  e.mapIntegralClosure.trans
    (IsIntegralClosure.equiv (w.RootRing M) _ (w.FieldOfFractions M) (w.NormalRing M))

theorem finite_closure : Module.Finite (w.RootRing M) (w.Closure M) := by
  have : Module.Finite (w.RootRing M) (w.NormalRing M) := w.finite_ring
  exact Module.Finite.of_surjective w.normalization.symm.toLinearMap w.normalization.symm.surjective

end Weight

end UniformSkoda.Toroidal
