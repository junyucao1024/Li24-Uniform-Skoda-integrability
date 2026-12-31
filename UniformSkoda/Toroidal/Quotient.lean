module

public import UniformSkoda.Toroidal.Closure

/-!
# The distinguished fraction on the normalized cyclic cover

Its power is a product of the remaining old coordinates. In particular
the denominator can vanish on the stratum where the quotient is a unit.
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

variable [NeZero M]

@[expose] def rest (M : ℕ) (i : Idx r) : w.RootRing M :=
  ∏ j ∈ Finset.univ.erase i, w.original M j ^ w.m j

@[expose] def quotient (M : ℕ) [NeZero M] (i : Idx r) : FractionRing (w.RootRing M) :=
  algebraMap (w.RootRing M) (FractionRing (w.RootRing M)) (w.tau M ^ (M / w.m i)) /
  algebraMap (w.RootRing M) (FractionRing (w.RootRing M)) (w.original M i)

theorem quotient_mul (i : Idx r) :
    w.quotient M i * algebraMap (w.RootRing M) (FractionRing (w.RootRing M)) (w.original M i) =
      algebraMap (w.RootRing M) (FractionRing (w.RootRing M)) (w.tau M ^ (M / w.m i)) := by
  unfold quotient
  apply div_mul_cancel₀
  exact mt IsFractionRing.to_map_eq_zero_iff.mp (w.original_ne _)

theorem quotient_pow {i : Idx r} (hd : w.m i ∣ M) :
    w.quotient M i ^ w.m i = algebraMap (w.RootRing M) (FractionRing (w.RootRing M)) (w.rest M i) := by
  have hn : algebraMap (w.RootRing M) (FractionRing (w.RootRing M)) (w.original M i) ≠ 0 :=
    mt IsFractionRing.to_map_eq_zero_iff.mp (w.original_ne _)
  apply mul_right_cancel₀ (pow_ne_zero (w.m i) hn)
  rw [← mul_pow,quotient_mul,← map_pow,← pow_mul,Nat.div_mul_cancel hd,relation,
    ← map_pow,← map_mul,rest,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem quotient_integral {i : Idx r} (hd : w.m i ∣ M) :
    IsIntegral (w.RootRing M) (w.quotient M i) :=
  IsIntegral.of_pow (w.pos i) ((w.quotient_pow hd).symm ▸ isIntegral_algebraMap)

@[expose] def branchSection {i : Idx r} (hd : w.m i ∣ M) : w.Closure M :=
  ⟨w.quotient M i,w.quotient_integral hd⟩

theorem branchSection_mul {i : Idx r} (hd : w.m i ∣ M) :
    w.branchSection hd * algebraMap (w.RootRing M) (w.Closure M) (w.original M i) =
      algebraMap (w.RootRing M) (w.Closure M) (w.tau M ^ (M / w.m i)) :=
  Subtype.ext (w.quotient_mul i)

theorem branchSection_pow {i : Idx r} (hd : w.m i ∣ M) :
    w.branchSection hd ^ w.m i =
      algebraMap (w.RootRing M) (w.Closure M) (w.rest M i) :=
  Subtype.ext (w.quotient_pow hd)

end Weight

end UniformSkoda.Toroidal
