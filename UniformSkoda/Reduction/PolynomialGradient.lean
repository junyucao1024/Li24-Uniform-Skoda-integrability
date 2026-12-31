module

public import UniformSkoda.Reduction.SmoothCurve
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.TypeStar

/-!
# Generation by equations with spanning gradients

For a smooth quotient of a polynomial ring, a relation whose relative
partials vanish at a point belongs to the product of the defining ideal
with the maximal ideal of that point. This follows from the split
injection of the conormal module into the free module of differentials.

Nakayama's lemma then gives the required common denominator for a set
of equations whose gradients span the full space of relations.
-/

public section
noncomputable section

open Set MvPolynomial KaehlerDifferential TensorProduct
open scoped Pointwise

namespace UniformSkoda.Reduction

variable {S : Type*} [CommRing S] [Algebra ℂ S] {d : ℕ}

namespace PolynomialGradient

local notation "A" => MvPolynomial (Fin d) S

variable (p : ComplexPoint (MvPolynomial (Fin d) S))

/-- Relative gradient over the coefficient algebra, evaluated at a
complex point. -/
@[expose] def grad (f : A) : Fin d → ℂ := fun i => p (MvPolynomial.pderiv i f)

@[simp]
theorem grad_zero : grad p 0 = 0 := by
  ext i
  simp [grad]

theorem grad_add (f g : A) : grad p (f + g) = grad p f + grad p g := by
  ext i
  simp [grad]

theorem grad_sub (f g : A) : grad p (f - g) = grad p f - grad p g := by
  ext i
  simp [grad]

theorem grad_mul_of_zero (f : A) {g : A} (hg : p g = 0) :
    grad p (f * g) = p f • grad p g := by
  ext i
  simp [grad, hg]

/-- At a common zero the gradients of generators span the gradients
of the entire ideal. -/
theorem grad_span (G : Set A) (hG : Ideal.span G ≤ RingHom.ker p.toRingHom) :
    Submodule.span ℂ (grad p '' (Ideal.span G : Set A)) =
      Submodule.span ℂ (grad p '' G) := by
  apply le_antisymm _ (Submodule.span_mono (image_mono Ideal.subset_span))
  apply Submodule.span_le.mpr
  rintro _ ⟨g, hg, rfl⟩
  change g ∈ Submodule.span A G at hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => exact (grad_zero p).symm ▸ Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [grad_add]
    exact Submodule.add_mem _ hx hy
  | smul r x hx h =>
    rw [smul_eq_mul, grad_mul_of_zero p r (show p x = 0 from hG hx)]
    exact Submodule.smul_mem _ _ h

/-- Every linear combination of gradients of relations is itself the
gradient of a relation. -/
theorem exists_grad_of_mem {J : Ideal A} (hJ : J ≤ RingHom.ker p.toRingHom)
    {v : Fin d → ℂ} (hv : v ∈ Submodule.span ℂ (grad p '' (J : Set A))) :
    ∃ g ∈ J, grad p g = v := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, J.zero_mem, grad_zero p⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨g, hg, rfl⟩ := hy
    exact ⟨f + g, J.add_mem hf hg, grad_add p f g⟩
  | smul r x _ hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    refine ⟨algebraMap ℂ A r * f, J.mul_mem_left _ hf, ?_⟩
    rw [grad_mul_of_zero p _ (show p f = 0 from hJ hf), p.commutes]
    rfl

omit [Algebra ℂ S] in
private theorem mem_mul_of_mem_cotangent {I m : Ideal A} (h : I ≤ m) (f : I)
    (hf : I.toCotangent f ∈ m • (⊤ : Submodule A I.Cotangent)) :
    f.val ∈ m * I := by
  rw [← I.toCotangent_range, ← Submodule.map_top, ← Submodule.map_smul''] at hf
  obtain ⟨g, hg, he⟩ := hf
  have hdiff := I.toCotangent_eq.mp he
  have hg' : g.val ∈ m * I := by
    have hm : g.val ∈ (m • (⊤ : Submodule A I)).map I.subtype := ⟨g, hg, rfl⟩
    rwa [Submodule.map_smul'', Submodule.map_subtype_top, smul_eq_mul] at hm
  have hsub : I ^ 2 ≤ m * I := by rw [pow_two]; exact Ideal.mul_mono_left h
  simpa using (m * I).sub_mem hg' (hsub hdiff)

private theorem mem_mul_of_grad_zero_ker {B : Type*} [CommRing B] [Algebra S B]
    [Algebra A B] [IsScalarTower S A B] [Algebra.FormallySmooth S B]
    (hsurj : Function.Surjective (algebraMap A B))
    (hm : RingHom.ker (algebraMap A B) ≤ RingHom.ker p.toRingHom)
    (f : RingHom.ker (algebraMap A B)) (hf : grad p f.val = 0) :
    f.val ∈ RingHom.ker p.toRingHom * RingHom.ker (algebraMap A B) := by
  obtain ⟨l, hl⟩ :=
    (Algebra.FormallySmooth.iff_split_injection (R := S) hsurj).mp inferInstance
  apply mem_mul_of_mem_cotangent hm
  have he := DFunLike.congr_fun hl (Ideal.toCotangent _ f)
  rw [LinearMap.comp_apply, LinearMap.id_apply, kerCotangentToTensor_toCotangent] at he
  rw [← he, ← (mvPolynomialBasis S (Fin d)).sum_repr (D S A f.val),
    TensorProduct.tmul_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mvPolynomialBasis_repr_apply, TensorProduct.tmul_smul, map_smul]
  exact Submodule.smul_mem_smul
    (show p (MvPolynomial.pderiv i f.val) = 0 from congrFun hf i) Submodule.mem_top

/-- The conormal injection for a smooth quotient remains injective in
the fibre over a complex point. -/
theorem mem_mul_of_grad_zero {I : Ideal A} [Algebra.FormallySmooth S (A ⧸ I)]
    (hI : I ≤ RingHom.ker p.toRingHom) {f : A} (hf : f ∈ I) (hz : grad p f = 0) :
    f ∈ RingHom.ker p.toRingHom * I := by
  have hsurj : Function.Surjective (algebraMap A (A ⧸ I)) := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (algebraMap A (A ⧸ I)) = I := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have h := mem_mul_of_grad_zero_ker p hsurj (hker.symm ▸ hI) ⟨f, hker.symm ▸ hf⟩ hz
  change f ∈ _ at h
  rwa [hker] at h

/-- Spanning gradients suffice to generate the whole defining ideal
on a principal neighbourhood of the point. -/
theorem exists_local_generator {I J : Ideal A} [Algebra.FormallySmooth S (A ⧸ I)]
    (hfg : I.FG) (hI : I ≤ RingHom.ker p.toRingHom) (hJ : J ≤ I)
    (h : Submodule.span ℂ (grad p '' (I : Set A)) ≤
      Submodule.span ℂ (grad p '' (J : Set A))) :
    ∃ r : A, p r ≠ 0 ∧ ∀ f ∈ I, r * f ∈ J := by
  have hle : I ≤ J ⊔ RingHom.ker p.toRingHom • I := by
    intro f hf
    obtain ⟨g, hg, he⟩ := exists_grad_of_mem p (hJ.trans hI)
      (h (Submodule.subset_span (show grad p f ∈ _ from ⟨f, hf, rfl⟩)))
    have hd := mem_mul_of_grad_zero p hI (I.sub_mem hf (hJ hg))
      (by rw [grad_sub, he, sub_self])
    exact Submodule.mem_sup.mpr ⟨g, hg, f - g, hd, add_sub_cancel ..⟩
  obtain ⟨r, hr, hgen⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hfg le_rfl hle
  have hpr : p (r - 1) = 0 := hr
  rw [map_sub, map_one, sub_eq_zero] at hpr
  exact ⟨r, by rw [hpr]; exact one_ne_zero, fun f hf =>
    hgen (Submodule.smul_mem_pointwise_smul _ _ _ hf)⟩

end PolynomialGradient

end UniformSkoda.Reduction
