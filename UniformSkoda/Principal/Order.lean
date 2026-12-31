module

public import Hironaka.Manifold.Snc.Coherence
import Mathlib.Tactic

/-!
# Recovering a multiplicity from the two ideals

A label will be a hypersurface together with its positive order. Use
containment in powers of its ideal at the point. This also handles a
hypersurface having disconnected pieces of different orders.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Principal

variable {R : Type*} [CommRing R]

/-- Exact order of an ideal along another ideal. -/
@[expose] def Exact (J V : Ideal R) (k : ℕ) : Prop := J ≤ V ^ k ∧ ¬ J ≤ V ^ (k+1)

theorem Exact.unique {J V : Ideal R} {k l : ℕ} (h : Exact J V k) (h' : Exact J V l) :
    k = l := le_antisymm (le_of_not_gt fun he => h'.2 (h.1.trans (Ideal.pow_le_pow_right he)))
    (le_of_not_gt fun he => h.2 (h'.1.trans (Ideal.pow_le_pow_right he)))

theorem exact_product [IsDomain R] {ι : Type*} [Fintype ι] (g : ι → R)
    (m : ι → ℕ) (i : ι) (hp : Prime (g i)) (hne : ∀ j, j ≠ i → ¬ g i ∣ g j) :
    Exact (Ideal.span {∏ j, g j ^ m j}) (Ideal.span {g i}) (m i) := by
  classical
  rw [Exact,Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.span_singleton_le_span_singleton,Ideal.span_singleton_le_span_singleton,
    ← Finset.mul_prod_erase _ (fun j => g j ^ m j) (Finset.mem_univ i)]
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero),hp.dvd_finsetProd_iff]
  rintro ⟨j,hj,hij⟩
  exact hne j (Finset.mem_erase.mp hj).1 (hp.dvd_of_dvd_pow hij)

/-- Complete a finite list of exponents by zeros on the other branches
through the point. -/
theorem extend_product {ι R' : Type*} [CommMonoid R'] [DecidableEq ι] {P : ι → Prop} [Fintype {i // P i}]
    (s : Finset ι) (hs : ∀ i ∈ s, P i) (a : ι → ℕ) (g : ι → R') :
    ∏ i ∈ s, g i ^ a i =
      ∏ i : {i // P i}, g i.val ^ (if i.val ∈ s then a i.val else 0) := by
  classical
  let t := (univ.image (Subtype.val : {i // P i} → ι)).toFinset
  have ht (i : ι) : i ∈ t ↔ P i := by simp [t]
  rw [← Finset.prod_subtype t ht (fun i => g i ^ (if i ∈ s then a i else 0))]
  refine (Finset.prod_congr rfl ?_).trans (Finset.prod_subset (fun i hi => (ht i).mpr
    (hs i hi)) ?_)
  · intro i hi
    simp [hi]
  · intro i _ hi
    simp [hi]

end UniformSkoda.Principal
