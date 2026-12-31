module

public import UniformSkoda.Toroidal.Normalization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Normality of a subring cut out by a lattice

Inside a polynomial ring we keep precisely the terms whose degrees
belong to a sublattice. Dropping all other coefficients is a module
retraction. An integral fraction of the smaller ring is a polynomial,
and the retraction recovers it in the smaller ring.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open AddMonoidAlgebra

/-- Descent of integral closedness along a module retraction. -/
theorem normal_of_retraction {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    (f : A →+* B) (g : B → A) (hf : Function.LeftInverse g f)
    (hg : ∀ a b, g (f a * b) = a * g b) : IsIntegrallyClosed A := by
  let := f.toAlgebra
  let j := Algebra.ofId A (FractionRing B)
  have hj : Function.Injective j :=
    (IsFractionRing.injective B (FractionRing B)).comp hf.injective
  let F : FractionRing A →ₐ[A] FractionRing B := IsFractionRing.liftAlgHom hj
  have hF (a : A) : F (algebraMap A (FractionRing A) a) =
      algebraMap B (FractionRing B) (f a) := F.commutes a
  apply (isIntegrallyClosed_iff (FractionRing A)).mpr
  intro x hx
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (R := B) ((hx.map F).tower_top)
  obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective A x
  have hq' : algebraMap A (FractionRing A) q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have he' := (div_eq_iff hq').mp he
  have h : f p = f q * b := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [← hF, he', map_mul, map_mul, hb, hF, mul_comm]
  refine ⟨g b, ?_⟩
  have hp : p = q * g b := (hf p).symm.trans ((congrArg g h).trans (hg q b))
  rw [hp,map_mul,mul_comm] at he'
  exact mul_right_cancel₀ hq' he'

section

variable {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    (f : P →+ Q) (hf : Function.Injective f)

include hf in
theorem restrict_extension (p : AddMonoidAlgebra ℂ P) :
    comapDomain f hf (mapDomainRingHom ℂ f p) = p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add,comapDomain_add,h,k]
  | single m c => rw [mapDomainRingHom_apply,mapDomain_single,comapDomain_single_map]

include hf in
theorem restrict_multiple
    (hd : ∀ a b, f a + b ∈ range f → b ∈ range f)
    (p : AddMonoidAlgebra ℂ P) (q : AddMonoidAlgebra ℂ Q) :
    comapDomain f hf (mapDomainRingHom ℂ f p * q) = p * comapDomain f hf q := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add,add_mul,comapDomain_add,h,k,add_mul]
  | single m c =>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h k => rw [mul_add,comapDomain_add,h,k,comapDomain_add,mul_add]
    | single n d =>
      rw [mapDomainRingHom_apply,mapDomain_single,single_mul_single]
      by_cases hn : n ∈ range f
      · obtain ⟨m',rfl⟩ := hn
        rw [← map_add,comapDomain_single_map,comapDomain_single_map,single_mul_single]
      rw [comapDomain_single_of_notMem_range (mt (hd m n) hn),
        comapDomain_single_of_notMem_range hn,mul_zero]

end

end UniformSkoda.Toroidal
