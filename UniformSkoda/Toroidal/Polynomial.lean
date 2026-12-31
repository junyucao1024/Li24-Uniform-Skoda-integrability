module

public import UniformSkoda.Toroidal.Retraction

/-!
# The polynomial realization of the saturated monoid

Write each old parameter as an M-th power and write the new parameter
as the corresponding product with multiplicities. The saturated algebra
is the subring of polynomials supported on the resulting lattice.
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

abbrev RootRing (M : ℕ) := AddMonoidAlgebra ℂ (w.raw M)

abbrev NormalRing (M : ℕ) := AddMonoidAlgebra ℂ (w.normalized M)

/-- Degrees in the polynomial overring. -/
@[expose] def degrees (M : ℕ) : w.normalized M →+ (Idx r →₀ ℕ) where
  toFun a := Finsupp.equivFunOnFinite.symm fun i => (a.val (w.dilate M (axis i))).toNat
  map_zero' := by ext; simp
  map_add' a b := by
    ext i
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply,AddSubmonoid.coe_add,
      LinearMap.add_apply,add_apply]
    exact Int.toNat_add (a.property i) (b.property i)

@[simp] theorem degree_at (a : w.normalized M) (i : Idx r) :
    (w.degrees M a i : ℤ) = a.val (w.dilate M (axis i)) :=
  Int.toNat_of_nonneg (a.property i)

theorem degrees_injective (hM : 0 < M) : Function.Injective (w.degrees M) := by
  intro a b hab
  apply Subtype.ext
  have h : (M : ℤ) • a.val = (M : ℤ) • b.val := by
    rw [← w.expansion,← w.expansion]
    simp only [← degree_at,hab]
  apply LinearMap.ext
  intro x
  have he := LinearMap.congr_fun h x
  rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at he
  exact mul_left_cancel₀ (by positivity : (M : ℤ) ≠ 0) he

theorem degree_cancel (a : w.normalized M) (b : Idx r →₀ ℕ)
    (h : w.degrees M a + b ∈ range (w.degrees M)) : b ∈ range (w.degrees M) := by
  obtain ⟨c,hc⟩ := h
  have h (i : Idx r) : (c.val - a.val) (w.dilate M (axis i)) = b i := by
    rw [LinearMap.sub_apply,← degree_at,← degree_at,hc,add_apply,Nat.cast_add]
    omega
  refine ⟨⟨c.val - a.val,fun i => (h i).symm ▸ Int.natCast_nonneg _⟩,?_⟩
  ext i
  apply Nat.cast_injective (R := ℤ)
  exact (w.degree_at _ i).trans (h i)

theorem polynomial_embedding (hM : 0 < M) :
    Function.Injective (mapDomainRingHom ℂ (w.degrees M)) :=
  mapDomain_injective (w.degrees_injective hM)

scoped instance [NeZero M] : IsDomain (w.NormalRing M) :=
  (w.polynomial_embedding (NeZero.pos M)).isDomain _

theorem normal [NeZero M] : IsIntegrallyClosed (w.NormalRing M) := by
  have hi := w.degrees_injective (NeZero.pos M)
  exact normal_of_retraction (mapDomainRingHom ℂ (w.degrees M)) (comapDomain _ hi)
    (restrict_extension _ hi) (restrict_multiple _ hi w.degree_cancel)

end Weight

end UniformSkoda.Toroidal
