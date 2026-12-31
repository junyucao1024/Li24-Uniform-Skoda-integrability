module

public import UniformSkoda.Toroidal.Orthant

/-!
# Integral tests for membership in a rational cone
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open Desingularization.SemistableReduction KnudsenMumfordWaterman

variable {r : ℕ} {s t : Finset (Vec r)} {x : Vec r}

@[expose] def Cone (s : Finset (Vec r)) (x : Vec r) : Prop :=
  ∃ k : ℤ, 0 < k ∧ ∃ a : Vec r → ℤ, (∀ v ∈ s, 0 ≤ a v) ∧
    k • x = ∑ v ∈ s, a v • v

theorem Cone.mono (h : Cone s x) (hs : s ⊆ t) : Cone t x := by
  obtain ⟨k,hk,a,ha,he⟩ := h
  refine ⟨k,hk,fun v => if v ∈ s then a v else 0,fun v _ => ?_,he.trans ?_⟩
  · change 0 ≤ if v ∈ s then a v else 0
    split <;> [apply ha _ ‹_›; rfl]
  refine Finset.sum_subset_zero_on_sdiff hs ?_ ?_
  · intro i hi
    simp [(Finset.mem_sdiff.mp hi).2]
  · intro i hi
    simp [hi]

theorem Cone.le (h : Cone s x) {u v : Word r} (hu : ∀ i ∈ s, u i ≤ v i) :
    u x ≤ v x := by
  obtain ⟨k,hk,a,ha,he⟩ := h
  apply le_of_mul_le_mul_left _ hk
  rw [← smul_eq_mul,← map_smul,← smul_eq_mul,← map_smul,he,map_sum,map_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hu _ hi) (ha _ hi)

theorem Cone.nonneg (h : Cone s x) {u : Word r} (hu : ∀ i ∈ s, 0 ≤ u i) :
    0 ≤ u x :=
  h.le (u := 0) hu

theorem Cone.dilate_mem (h : Cone s x) :
    ∃ k : ℤ, k ≠ 0 ∧ k • x ∈ Submodule.span ℤ (s : Set (Vec r)) := by
  obtain ⟨k,hk,a,_,he⟩ := h
  exact ⟨k,hk.ne',he.symm ▸ Submodule.sum_mem _ fun v hv =>
    Submodule.smul_mem _ _ (Submodule.subset_span hv)⟩

theorem of_rational (h : toRatVec x ∈ rationalCone s) : Cone s x := by
  obtain ⟨a,ha,he⟩ := h
  let k := ∏ v ∈ s, (a v).den
  have hk : 0 < k := Finset.prod_pos fun _ _ => Rat.den_pos _
  let b := fun v => (a v).num * (↑(k / (a v).den) : ℤ)
  have hb (v) (hv : v ∈ s) : (b v : ℚ) = (k : ℚ) * a v := by
    obtain ⟨n,hn⟩ : (a v).den ∣ k := Finset.dvd_prod_of_mem (fun v => (a v).den) hv
    unfold b
    rw [hn,Nat.mul_div_cancel_left n (Rat.den_pos _)]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  refine ⟨k,by exact_mod_cast hk,b,fun v _ =>
    mul_nonneg (Rat.num_nonneg.mpr (ha v)) (by positivity),?_⟩
  ext i
  apply (Int.cast_inj (α := ℚ)).mp
  have hi := congrFun he i
  simp only [toRatVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hi
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  push_cast
  rw [hi,Finset.mul_sum]
  exact Finset.sum_congr rfl fun v hv => by rw [hb _ hv,mul_assoc]

theorem rational_axes (hx : 0 ≤ x) : toRatVec x ∈ rationalCone (axes r) := by
  refine ⟨fun v => ∑ i, (x i : ℚ) * max (v i : ℚ) 0, ?_, ?_⟩
  · intro v
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast hx i) (le_max_right _ _)
  ext i
  rw [axes,Finset.sum_image axis_inj.injOn]
  simp [Finset.sum_apply,axis_apply,toRatVec]
  rw [Fintype.sum_eq_single i]
  · norm_num
  · intro j hj; simp [hj]

theorem of_orthant (h : toRatVec x ∈ rationalCone (axes r)) : 0 ≤ x := by
  intro i
  exact (of_rational h).nonneg (u := coord i) fun v hv => by
    obtain ⟨j,rfl⟩ := mem_axes.mp hv
    simp [axis_apply]
    split <;> norm_num

end UniformSkoda.Toroidal
