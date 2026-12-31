module

public import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman

/-!
# The lattice of the ramified monomial chart

Keep one extra unit among the coordinates, of weight one. The other
weights are the multiplicities of the vertical divisors. The coordinate
for the unit in the new lattice is the order of the new base parameter.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Desingularization.SemistableReduction KnudsenMumfordWaterman

abbrev Idx (r : ℕ) := Fin (r + 1)
abbrev Vec (r : ℕ) := Idx r → ℤ
abbrev Word (r : ℕ) := Vec r →ₗ[ℤ] ℤ

variable {r : ℕ}

@[expose] def axis (i : Idx r) : Vec r := Pi.single i 1
@[expose] def axes (r : ℕ) : Finset (Vec r) := Finset.univ.image axis

theorem axis_apply (i j : Idx r) : axis i j = if j = i then 1 else 0 :=
  Pi.single_apply _ _ _

@[simp] theorem axis_self (i : Idx r) : axis i i = 1 := by simp [axis]

theorem axis_inj : Function.Injective (axis (r := r)) := by
  intro i j h
  by_contra ne
  have := congrFun h i
  simp [axis_apply,ne] at this

theorem mem_axes {x : Vec r} : x ∈ axes r ↔ ∃ i, x = axis i := by
  simp [axes,eq_comm]

theorem expand_vec (x : Vec r) : (∑ i, x i • axis i) = x := by
  ext i
  simp [Finset.sum_apply, axis_apply]

@[expose] def coord (i : Idx r) : Word r := LinearMap.proj i

@[simp] theorem coord_apply (i : Idx r) (x : Vec r) : coord i x = x i := rfl

theorem word_apply (a : Word r) (x : Vec r) : a x = ∑ i, a (axis i) * x i := by
  conv_lhs => rw [← expand_vec x, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

@[ext] structure Weight (r : ℕ) where
  m : Idx r → ℕ
  pos : ∀ i, 0 < m i
  unit : m 0 = 1

namespace Weight

variable (w : Weight r)

@[expose] def ht : Word r where
  toFun v := ∑ i, (w.m i : ℤ) * v i
  map_add' v z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.mul_sum,mul_left_comm]

@[simp] theorem ht_axis (i : Idx r) : w.ht (axis i) = w.m i := by
  simp [ht,axis_apply]

@[simp] theorem ht_zero_axis : w.ht (axis 0) = 1 := by rw [ht_axis,w.unit]; rfl

/-- Replace the unit coordinate by the one determined by
`∏ zᵢ ^ mᵢ = τ ^ M`. -/
@[expose] def expand (M : ℕ) : Vec r →ₗ[ℤ] Vec r where
  toFun v := v + ((M : ℤ) * v 0 - w.ht v) • axis 0
  map_add' v x := by
    simp only [Pi.add_apply,map_add,mul_add]
    rw [add_sub_add_comm,add_smul]
    abel
  map_smul' a v := by
    simp only [Pi.smul_apply,smul_eq_mul,map_smul,RingHom.id_apply,smul_add,smul_smul]
    rw [mul_sub,mul_left_comm (M : ℤ)]

@[simp] theorem ht_expand (M : ℕ) (x : Vec r) : w.ht (w.expand M x) = (M : ℤ) * x 0 := by
  change w.ht (x + ((M : ℤ) * x 0 - w.ht x) • axis 0) = _
  rw [map_add,map_smul,ht_zero_axis,smul_eq_mul,mul_one,add_sub_cancel]

theorem expand_apply (M : ℕ) (x : Vec r) {i : Idx r} (hi : i ≠ 0) :
    w.expand M x i = x i := by simp [expand,axis_apply,hi]

theorem expand_inj {M : ℕ} (hM : 0 < M) : Function.Injective (w.expand M) := by
  intro x y he
  have h := congrArg w.ht he
  rw [ht_expand,ht_expand] at h
  ext i
  by_cases hi : i = 0
  · subst i
    exact mul_left_cancel₀ (by positivity : (M : ℤ) ≠ 0) h
  rw [← w.expand_apply M x hi,← w.expand_apply M y hi,he]

theorem lift (v : Vec r) (j : ℤ) {M : ℕ} (he : w.ht v = (M : ℤ) * j) :
    ∃ x, w.expand M x = v ∧ x 0 = j := by
  let x := v + (j - v 0) • axis 0
  have hx : x 0 = j := by simp [x]
  refine ⟨x,?_,hx⟩
  change x + ((M : ℤ) * x 0 - w.ht x) • axis 0 = v
  rw [hx,← he]
  simp only [x,map_add,map_smul,ht_zero_axis,smul_eq_mul,mul_one]
  rw [add_assoc,← add_smul,show j - v 0 + (w.ht v - (w.ht v + (j - v 0))) = 0 by abel,
    zero_smul,add_zero]

end Weight

end UniformSkoda.Toroidal
