module

public import UniformSkoda.Toroidal.Basis

/-!
# Characters on the dense torus of a cyclic base change
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Desingularization.SemistableReduction KnudsenMumfordWaterman

variable {r M : ℕ} {w : Weight r}

abbrev Tuple (r : ℕ) := Idx r → ℂ

/-- Evaluation in the independent coordinates, with τ in position zero. -/
@[expose] def charVal (z : Tuple r) (a : Word r) : ℂ := ∏ i, z i ^ (a (axis i))

@[simp] theorem charVal_zero (z : Tuple r) : charVal z 0 = 1 := by simp [charVal]

@[simp] theorem charVal_coord (z : Tuple r) (i : Idx r) : charVal z (coord i) = z i := by
  simp [charVal,axis_apply,apply_ite]

theorem charVal_ne {z : Tuple r} (hz : ∀ i, z i ≠ 0) (a : Word r) : charVal z a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hz i)

theorem charVal_mul (z z' : Tuple r) (a : Word r) :
    charVal (z * z') a = charVal z a * charVal z' a := by
  simp [charVal,mul_zpow,Finset.prod_mul_distrib]

theorem charVal_div (z z' : Tuple r) (a : Word r) :
    charVal (z / z') a = charVal z a / charVal z' a := by
  simp [charVal,div_zpow,Finset.prod_div_distrib]

theorem charVal_smul (z : Tuple r) (a : Word r) (k : ℤ) :
    charVal z (k • a) = charVal z a ^ k := by
  simp only [charVal,LinearMap.smul_apply,smul_eq_mul,← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_comm,zpow_mul]

theorem charVal_nat (z : Tuple r) (a : Word r) (k : ℕ) :
    charVal z ((k : ℤ) • a) = charVal z a ^ k := by rw [charVal_smul,zpow_natCast]

variable {z : Tuple r} (hz : ∀ i, z i ≠ 0)

include hz in
theorem charVal_add (a b : Word r) :
    charVal z (a + b) = charVal z a * charVal z b := by
  simp only [charVal,LinearMap.add_apply,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hz i) _ _

include hz in
theorem charVal_sub (a b : Word r) :
    charVal z (a - b) = charVal z a / charVal z b := by
  simp only [charVal,LinearMap.sub_apply,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_sub₀ (hz i) _ _

include hz in
theorem charVal_sum {ι : Type*} (s : Finset ι) (f : ι → Word r) :
    charVal z (∑ i ∈ s, f i) = ∏ i ∈ s, charVal z (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,charVal_add hz,ih]

/-- The free torus variables in the cyclic cover. -/
@[expose] def input (f : Tuple r) (τ : ℂ) : Tuple r := Function.update f 0 τ

@[simp] theorem input_zero (f : Tuple r) (τ : ℂ) : input f τ 0 = τ := by simp [input]

theorem input_of_ne (f : Tuple r) (τ : ℂ) {i : Idx r} (hi : i ≠ 0) : input f τ i = f i :=
  Function.update_of_ne hi _ _

theorem input_ne {f : Tuple r} {τ : ℂ} (hf : ∀ i, f i ≠ 0) (ht : τ ≠ 0) :
    ∀ i, input f τ i ≠ 0 := by
  intro i
  by_cases hi : i = 0
  · rwa [hi,input_zero]
  rw [input_of_ne _ _ hi]
  exact hf i

namespace Weight

variable (w : Weight r) (M : ℕ)

/-- The old divisor coordinates as characters of the new torus. -/
@[expose] def old (i : Idx r) : Word r := (coord i).comp (w.expand M)

@[simp] theorem old_apply (i : Idx r) (x : Vec r) : w.old M i x = w.expand M x i := rfl

theorem old_ne {i : Idx r} (hi : i ≠ 0) : w.old M i = coord i :=
  LinearMap.ext fun x => w.expand_apply M x hi

theorem ramification :
    (∑ i, (w.m i : ℤ) • w.old M i) = (M : ℤ) • coord 0 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,old_apply,coord_apply,smul_eq_mul]
  exact w.ht_expand M x

@[expose] def prod (f : Tuple r) : ℂ := ∏ i, f i ^ w.m i

theorem ne_of_prod {f : Tuple r} (hf : w.prod f ≠ 0) (i : Idx r) : f i ≠ 0 :=
  (pow_ne_zero_iff (w.pos i).ne').mp (Finset.prod_ne_zero_iff.mp hf i (Finset.mem_univ i))

include hz in
theorem prod_charVal :
    w.prod (fun i => charVal z (w.old M i)) = z 0 ^ M := by
  simp only [prod,← charVal_nat,← charVal_sum hz,ramification]
  rw [charVal_nat,charVal_coord]

variable {M}

theorem recover {f : Tuple r} {τ : ℂ} (ht : τ ≠ 0) (he : w.prod f = τ ^ M)
    (i : Idx r) : charVal (input f τ) (w.old M i) = f i := by
  have hf := w.ne_of_prod (he ▸ pow_ne_zero M ht : w.prod f ≠ 0)
  have hh (j : Idx r) (hj : j ≠ 0) : charVal (input f τ) (w.old M j) = f j := by
    rw [w.old_ne M hj,charVal_coord,input_of_ne _ _ hj]
  by_cases hi : i = 0
  · subst i
    have h := (w.prod_charVal (input_ne hf ht) M).trans he.symm
    rw [prod,prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ 0),
      ← Finset.mul_prod_erase _ (fun i => f i ^ w.m i) (Finset.mem_univ 0),w.unit,pow_one,
      pow_one,Finset.prod_congr (s₂ := Finset.univ.erase 0) rfl
        (show ∀ j ∈ Finset.univ.erase 0,
          charVal (input f τ) (w.old M j) ^ w.m j = f j ^ w.m j from
            fun j hj => by rw [hh j (Finset.mem_erase.mp hj).1])] at h
    exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ =>
      pow_ne_zero _ (hf j)) h
  exact hh i hi

end Weight

end UniformSkoda.Toroidal
