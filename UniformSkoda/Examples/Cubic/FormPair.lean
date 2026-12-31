module

public import UniformSkoda.Examples.Cubic.Family

/-!
# Absolute two-forms on a complex algebra

Use the actual second exterior power of the Kähler differentials.
For the cubic the ring on each chart has three differential generators.
It suffices to express the three pairwise products in terms of one form.
-/

public section
noncomputable section

open KaehlerDifferential Set

namespace UniformSkoda.Examples.Cubic.Form

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

/-- Absolute algebraic two-forms on a chart. -/
abbrev Two (A : Type*) [CommRing A] [Algebra ℂ A] := ⋀[A]^2 Ω[A⁄ℂ]

/-- The exact wedge dx ∧ dy. -/
@[expose] def pair (x y : A) : Two A :=
  exteriorPower.ιMulti A 2 ![D ℂ A x, D ℂ A y]

theorem pair_flip (x y : A) : pair x y = -pair y x := by
  have he : ![D ℂ A y, D ℂ A x] ∘ Equiv.swap (0 : Fin 2) 1 = ![D ℂ A x, D ℂ A y] := by
    funext j
    fin_cases j <;> simp
  unfold pair
  rw [← he, AlternatingMap.map_swap _ _ zero_ne_one]

@[simp] theorem pair_self (x : A) : pair x x = 0 :=
  (exteriorPower.ιMulti A 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl zero_ne_one

theorem pair_add (x y z : A) : pair (x + y) z = pair x z + pair y z := by
  rw [pair, map_add]
  exact AlternatingMap.map_vecCons_add _ _ _ _

theorem pair_mul (x y z : A) : pair (x * y) z = x • pair y z + y • pair x z := by
  simp only [pair, Derivation.leibniz, AlternatingMap.map_vecCons_add,
    AlternatingMap.map_vecCons_smul]

theorem pair_mul_right (x y z : A) : pair x (y * z) = y • pair x z + z • pair x y := by
  rw [pair_flip, pair_mul, pair_flip z, pair_flip y, smul_neg, smul_neg, ← neg_add, neg_neg]

@[simp] theorem pair_one (x : A) : pair 1 x = 0 := by
  have h := pair_mul 1 1 x
  simpa using h

@[simp] theorem pair_one_right (x : A) : pair x 1 = 0 := by
  rw [pair_flip, pair_one, neg_zero]

theorem pair_cube (x y : A) : pair (x ^ 3) y = (3 : A) • x ^ 2 • pair x y := by
  rw [pow_succ, pow_two, pair_mul, pair_mul]
  module

/-- Three is invertible in every complex algebra, including chart
rings with zero divisors. -/
theorem three_unit (A : Type*) [CommRing A] [Algebra ℂ A] : IsUnit (3 : A) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (3 : ℂ) ≠ 0)).map (algebraMap ℂ A)

private theorem pair_tuple (x y : A) :
    pair x y = exteriorPower.ιMulti A 2 (fun j => D ℂ A (![x,y] j)) := by
  unfold pair
  congr 1
  funext j
  fin_cases j <;> rfl

theorem pull_pair (φ : A →ₐ[ℂ] B) (x y : A) :
    pullForm φ 2 (pair x y) = pair (φ x) (φ y) := by
  rw [pair_tuple, pullForm_wedge, pair_tuple]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- A spanning criterion with three exact generators for the first
differentials and their pairwise exterior products. -/
theorem generates_of_three {t x y : A} {ω : Two A}
    (hs : Submodule.span A (D ℂ A '' {t, x, y}) = ⊤)
    (htx : pair t x ∈ Submodule.span A {ω}) (hty : pair t y ∈ Submodule.span A {ω})
    (hxy : pair x y ∈ Submodule.span A {ω}) :
    Submodule.span A {ω} = ⊤ := by
  apply top_unique
  rw [← exteriorPower.ιMulti_span_of_span A 2 Ω[A⁄ℂ] hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨a, ha, ha'⟩ := hv (mem_range_self 0)
  obtain ⟨b, hb, hb'⟩ := hv (mem_range_self 1)
  have he : v = ![D ℂ A a, D ℂ A b] := by
    funext j
    fin_cases j
    · exact ha'.symm
    · exact hb'.symm
  rw [he]
  change pair a b ∈ _
  rcases ha with (rfl | rfl | rfl) <;> rcases hb with (rfl | rfl | rfl)
  all_goals first
    | assumption
    | rw [pair_self]; exact Submodule.zero_mem _
    | rw [pair_flip]; apply Submodule.neg_mem; assumption

end UniformSkoda.Examples.Cubic.Form
