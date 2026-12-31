module

public import UniformSkoda.Toroidal.Cyclic

/-!
# The cyclic cover as a finite free algebra

The cyclic equation gives the full kernel of evaluation. This identifies
the affine semigroup ring with the pullback by the M-th power map,
including its central fibre.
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

open Polynomial

@[expose] def equation (M : ℕ) : Polynomial (CoordinateRing r) :=
  X ^ M - C (∏ i, (MvPolynomial.X i : CoordinateRing r) ^ w.m i)

@[simp] theorem order_eq : (w.equation M).natDegree = M :=
  natDegree_X_pow_sub_C _

theorem aeval_equation : aeval (w.tau M) (w.equation M) = 0 := by
  simp only [equation,map_sub,map_pow,aeval_X,aeval_C,map_prod,send_index,w.relation,sub_self]

theorem aeval_small (p : Polynomial (CoordinateRing r)) (hp : p.natDegree < M)
    (he : aeval (w.tau M) p = 0) : p = 0 := by
  have hs : ∑ j ∈ Finset.range M,
      algebraMap (CoordinateRing r) (w.RootRing M) (p.coeff j) * w.tau M ^ j = 0 := by
    rw [p.as_sum_range_C_mul_X_pow' hp] at he
    simpa only [map_sum,map_mul,aeval_C,map_pow,aeval_X] using he
  apply AddMonoidAlgebra.ext
  ext1 k
  rw [Polynomial.coeff_zero]
  by_cases hk : k < M
  · apply AddMonoidAlgebra.ext
    ext m
    have h := congrArg (fun x : w.RootRing M => x.coeff (w.exponent M k m)) hs
    simp only [AddMonoidAlgebra.coeff_sum,sum_apply,
      AddMonoidAlgebra.coeff_zero,zero_apply] at h ⊢
    rw [Finset.sum_eq_single k] at h
    · simpa [w.coeff_term _ hk hk] using h
    · intro j hj hjk
      rw [w.coeff_term _ (Finset.mem_range.mp hj) hk, ite_eq_right hjk]
    · exact fun hn => (hn (Finset.mem_range.mpr hk)).elim
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_le (le_of_not_gt hk))

theorem generated (x : w.RootRing M) :
    x ∈ (aeval (R := CoordinateRing r) (w.tau M)).range := by
  let S := (aeval (R := CoordinateRing r) (w.tau M)).range
  have h (a : Word r) (ha : a ∈ w.raw M) : single (⟨a,ha⟩ : w.raw M) 1 ∈ S := by
    induction ha using AddSubmonoid.closure_induction with
    | zero => exact S.one_mem
    | mem a ha =>
      rcases ha with rfl|⟨i,rfl⟩
      · exact ⟨X,aeval_X _⟩
      · exact ⟨C (MvPolynomial.X i),(aeval_C _ _).trans (w.send_index i)⟩
    | add a b ha hb h k =>
      have he := S.mul_mem h k
      rw [single_mul_single,one_mul] at he
      exact he
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact S.zero_mem
  | add _ _ h k => exact S.add_mem h k
  | single a c =>
    have hc : single (0 : w.raw M) c ∈ S :=
      ⟨C (MvPolynomial.C c),(aeval_C _ _).trans (w.send_constant c)⟩
    have he := S.mul_mem hc (h _ a.property)
    rw [single_mul_single,zero_add,mul_one] at he
    exact he

variable [NeZero M]

/-- Adjoining τ with its single monic relation. -/
def cyclic : IsAdjoinRootMonic (w.RootRing M) (w.equation M) where
  map := aeval (w.tau M)
  map_surjective := w.generated
  monic := monic_X_pow_sub_C _ (NeZero.ne M)
  ker_map := by
    have hm : (w.equation M).Monic := monic_X_pow_sub_C _ (NeZero.ne M)
    have hn : w.equation M ≠ 1 := fun h => NeZero.ne M <|
      (w.order_eq (M := M)).symm.trans ((congrArg natDegree h).trans natDegree_one)
    ext p
    rw [RingHom.mem_ker,Ideal.mem_span_singleton,← modByMonic_eq_zero_iff_dvd hm]
    change aeval (w.tau M) p = 0 ↔ _
    have he : aeval (w.tau M) (p %ₘ w.equation M) = aeval (w.tau M) p := by
      rw [modByMonic_eq_sub_mul_div,map_sub,map_mul,aeval_equation,zero_mul,sub_zero]
    constructor
    · intro h
      exact w.aeval_small _ ((natDegree_modByMonic_lt p hm hn).trans_eq w.order_eq) (he.trans h)
    · intro h
      rw [← he,h,map_zero]

theorem rank : Module.finrank (CoordinateRing r) (w.RootRing M) = M := by
  rw [Module.finrank_eq_card_basis w.cyclic.basis,Fintype.card_fin,order_eq]

/-- A finite cover of degree M with the indicated equation and its
finite normalization. The isomorphism on the first line sends the
adjoined root to the actual parameter. -/
theorem cyclic_normalization :
    (∃ e : AdjoinRoot (w.equation M) ≃ₐ[CoordinateRing r] w.RootRing M,
      e (AdjoinRoot.root (w.equation M)) = w.tau M) ∧
    Module.Finite (CoordinateRing r) (w.RootRing M) ∧
    Module.Free (CoordinateRing r) (w.RootRing M) ∧
    Module.finrank (CoordinateRing r) (w.RootRing M) = M ∧
    Module.Finite (w.RootRing M) (w.Closure M) ∧
    Nonempty (w.Closure M ≃ₐ[w.RootRing M] w.NormalRing M) := by
  refine ⟨⟨w.cyclic.adjoinRootAlgEquiv,?_⟩,w.cyclic.finite,
    Module.Free.of_basis w.cyclic.basis,w.rank,w.finite_closure,⟨w.normalization⟩⟩
  exact w.cyclic.adjoinRootAlgEquiv_apply_root.trans (aeval_X _)

@[simp] theorem cyclic_root : (w.cyclic (M := M)).root = w.tau M := aeval_X _

end Weight

end UniformSkoda.Toroidal
