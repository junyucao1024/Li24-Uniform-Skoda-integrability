module

public import UniformSkoda.Toroidal.Character
public import UniformSkoda.Toroidal.Sections

/-!
# Regular monomials, torus inverse and the map to the new base
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Desingularization.SemistableReduction KnudsenMumfordWaterman

variable {r M : ℕ} {w : Weight r}

namespace Cells

variable (D : Cells w M) (s : D.tops)

abbrev Affine := s.val → ℂ

/-- Chart coordinates of a point of the torus. -/
@[expose] def torus (z : Tuple r) : D.Affine s := fun i => charVal z (D.dual s i)

theorem torus_ne {z : Tuple r} (hz : ∀ i, z i ≠ 0) (i : s.val) : D.torus s z i ≠ 0 :=
  charVal_ne hz _

@[expose] def mono (a : Word r) (y : D.Affine s) : ℂ :=
  ∏ i, y i ^ (a (D.lifted s i)).toNat

theorem mono_torus {z : Tuple r} (hz : ∀ i, z i ≠ 0) {a : Word r}
    (ha : ∀ i : s.val, 0 ≤ a (D.lifted s i)) :
    D.mono s a (D.torus s z) = charVal z a := by
  conv_rhs => rw [← D.decompose_word s a,charVal_sum hz]
  apply Finset.prod_congr rfl
  intro i _
  rw [torus,← zpow_natCast,Int.toNat_of_nonneg (ha i),charVal_smul]

@[expose] def project (y : D.Affine s) : Tuple r := fun j => D.mono s (w.old M j) y

theorem project_apply (y : D.Affine s) (j : Idx r) :
    D.project s y j = ∏ i : s.val, y i ^ (i.val j).toNat := by
  simp [project,mono]

@[expose] def parameter (y : D.Affine s) : ℂ := D.mono s (coord 0) y

theorem parameter_apply (y : D.Affine s) :
    D.parameter s y = ∏ i : s.val, y i ^ (D.order s i).toNat := by simp [parameter,mono]

theorem parameter_ne_iff (y : D.Affine s) :
    D.parameter s y ≠ 0 ↔ ∀ i, y i ≠ 0 := by
  rw [parameter_apply,Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,forall_true_left]
  refine forall_congr' fun i => pow_ne_zero_iff ?_
  have := D.order_pos s i
  omega

theorem parameter_torus {z : Tuple r} (hz : ∀ i, z i ≠ 0) :
    D.parameter s (D.torus s z) = z 0 := by
  rw [parameter,D.mono_torus s hz,charVal_coord]
  exact fun i => by rw [coord_apply,lifted_zero]; exact (D.order_pos s i).le

theorem project_torus {f : Tuple r} {τ : ℂ} (ht : τ ≠ 0) (he : w.prod f = τ ^ M) :
    D.project s (D.torus s (input f τ)) = f := by
  have hf := w.ne_of_prod (he ▸ pow_ne_zero M ht : w.prod f ≠ 0)
  ext1 j
  rw [project,D.mono_torus s (input_ne hf ht),w.recover ht he]
  intro i
  rw [Weight.old_apply,expand_lifted]
  exact (D.level s _ i.property).1 j

theorem input_eq (y : D.Affine s) (j : Idx r) :
    input (D.project s y) (D.parameter s y) j = ∏ i : s.val, y i ^ D.lifted s i j := by
  by_cases hj : j = 0
  · rw [hj,input_zero,parameter_apply]
    apply Finset.prod_congr rfl
    intro i _
    rw [lifted_zero,← zpow_natCast,Int.toNat_of_nonneg (D.order_pos s i).le]
  rw [input_of_ne _ _ hj,project_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [lifted_apply _ _ _ hj,← zpow_natCast,Int.toNat_of_nonneg ((D.level s _ i.property).1 j)]

theorem zpow_sum {ι : Type*} {c : ℂ} (hc : c ≠ 0) (t : Finset ι) (f : ι → ℤ) :
    c ^ (∑ i ∈ t, f i) = ∏ i ∈ t, c ^ f i := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add₀ hc,ih]

theorem charVal_input {y : D.Affine s} (hy : ∀ i, y i ≠ 0) (a : Word r) :
    charVal (input (D.project s y) (D.parameter s y)) a =
      ∏ i : s.val, y i ^ a (D.lifted s i) := by
  simp only [charVal,input_eq,← Finset.prod_zpow,← zpow_mul]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [word_apply a,zpow_sum (hy i)]
  exact Finset.prod_congr rfl fun j _ => by rw [mul_comm]

theorem torus_input {y : D.Affine s} (hy : ∀ i, y i ≠ 0) :
    D.torus s (input (D.project s y) (D.parameter s y)) = y := by
  ext1 j
  simp [torus,D.charVal_input s hy,dual_eval,apply_ite]

/-- The affine projective ratios extend through the toric boundary. -/
@[expose] def ratio (y : D.Affine s) (a : D.Section) : ℂ := D.mono s (D.word a - D.base s) y

theorem ratio_apply (y : D.Affine s) (a : D.Section) :
    D.ratio s y a = ∏ i, y i ^ D.power s a i := rfl

theorem ratio_torus {z : Tuple r} (hz : ∀ i, z i ≠ 0) (a : D.Section) :
    D.ratio s (D.torus s z) a = charVal z (D.word a) / charVal z (D.base s) := by
  rw [ratio,D.mono_torus s hz,charVal_sub hz]
  exact fun i => sub_nonneg.mpr (D.word_ge s _ i)

@[simp] theorem ratio_none (y : D.Affine s) : D.ratio s y ⟨s,none⟩ = 1 := by
  simp [ratio_apply]

@[simp] theorem ratio_some (y : D.Affine s) (i : s.val) : D.ratio s y ⟨s,some i⟩ = y i := by
  simp [ratio_apply,power_some,apply_ite]

theorem equation (y : D.Affine s) : w.prod (D.project s y) = D.parameter s y ^ M := by
  simp only [Weight.prod,project_apply,parameter_apply,← Finset.prod_pow,← pow_mul]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  apply Nat.cast_injective (R := ℤ)
  push_cast
  simp only [Int.toNat_of_nonneg (D.order_pos s i).le]
  rw [mul_comm,D.mul_order,Weight.ht,LinearMap.coe_mk,AddHom.coe_mk]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Int.toNat_of_nonneg ((D.level s _ i.property).1 j),mul_comm]

end Cells

end UniformSkoda.Toroidal
