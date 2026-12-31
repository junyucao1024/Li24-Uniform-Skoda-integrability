module

public import UniformSkoda.Reduction.PolynomialGradient
import Mathlib.Tactic.TypeStar

/-!
# Codimension from relative cotangent rank

For a quotient of a polynomial algebra in `d` variables the gradients
of all relations span the kernel in the right exact conormal sequence
over a complex point. Their rank plus the rank of the relative cotangent
module is therefore `d`. We compute this kernel after scalar extension to
the point, avoiding any constant-rank assumption on the ambient ring.
-/

public section
noncomputable section

open Set MvPolynomial KaehlerDifferential TensorProduct

namespace UniformSkoda.Reduction.PolynomialGradient

private theorem ker_baseChange_surjective {B M N : Type*} [CommRing B] [Algebra B ℂ]
    [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N] (L : M →ₗ[B] N)
    (h : Function.Surjective L) :
    LinearMap.ker (L.baseChange ℂ) = (LinearMap.ker L).baseChange ℂ := by
  have he : Function.Exact (L.ker.subtype.baseChange ℂ) (L.baseChange ℂ) := by
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
    exact lTensor_exact ℂ L.exact_subtype_ker_map h
  exact he.linearMap_ker_eq

private theorem finrank_fibre {B : Type*} [CommRing B] [Algebra ℂ B]
    (q : ComplexPoint B) (M : Type*) [AddCommGroup M] [Module B M]
    [Module.Flat B M] [Module.Finite B M] :
    let := q.toRingHom.toAlgebra
    Module.finrank ℂ (ℂ ⊗[B] M) = Module.rankAtStalk M q.prime := by
  let := q.toRingHom.toAlgebra
  let p : PrimeSpectrum ℂ := ⟨⊥, inferInstance⟩
  have hp : PrimeSpectrum.comap (algebraMap B ℂ) p = q.prime := by
    apply PrimeSpectrum.ext
    rfl
  have h := Module.rankAtStalk_baseChange (M := M) (R := B) p
  rw [Module.rankAtStalk_eq_finrank_of_free, hp] at h
  exact h

variable {S : Type*} [CommRing S] [Algebra ℂ S] {d : ℕ}

local notation "A" => MvPolynomial (Fin d) S

omit [Algebra ℂ S] in
private theorem mem_ker_iff {I : Ideal A} (x : (A ⧸ I) ⊗[A] Ω[A⁄S]) :
    x ∈ LinearMap.ker (mapBaseChange S A (A ⧸ I)) ↔
      ∃ f ∈ I, (1 : A ⧸ I) ⊗ₜ[A] D S A f = x := by
  have hs : Function.Surjective (algebraMap A (A ⧸ I)) := Ideal.Quotient.mk_surjective
  change x ∈ (LinearMap.ker (mapBaseChange S A (A ⧸ I))).restrictScalars A ↔ _
  rw [← range_kerCotangentToTensor S A (A ⧸ I) hs]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ y
    exact ⟨f.val, Ideal.Quotient.eq_zero_iff_mem.mp f.property,
      kerCotangentToTensor_toCotangent _ _ _ f |>.symm⟩
  · rintro ⟨f, hf, rfl⟩
    let g : RingHom.ker (algebraMap A (A ⧸ I)) := ⟨f, Ideal.Quotient.eq_zero_iff_mem.mpr hf⟩
    exact ⟨Ideal.toCotangent _ g, kerCotangentToTensor_toCotangent _ _ _ g⟩

/-- The dimension of the conormal image and the cotangent rank at a
smooth point add up to the number of polynomial variables. -/
theorem finrank_grad_span (I : Ideal A) [Algebra.Smooth S (A ⧸ I)]
    (q : ComplexPoint (A ⧸ I)) :
    Module.rankAtStalk Ω[A ⧸ I⁄S] q.prime +
      Module.finrank ℂ (Submodule.span ℂ (grad (q.comp (Ideal.Quotient.mkₐ ℂ I)) ''
        (I : Set A))) = d := by
  let := q.toRingHom.toAlgebra
  let L := mapBaseChange S A (A ⧸ I)
  let T := L.baseChange ℂ
  let b := ((mvPolynomialBasis S (Fin d)).baseChange (A ⧸ I)).baseChange ℂ
  have hs : Function.Surjective L :=
    mapBaseChange_surjective S A (A ⧸ I) Ideal.Quotient.mk_surjective
  have ht : Function.Surjective T := LinearMap.baseChange_surjective ℂ hs
  let p := q.comp (Ideal.Quotient.mkₐ ℂ I)
  have hb (f : A) :
      b.equivFun ((1 : ℂ) ⊗ₜ[A ⧸ I] ((1 : A ⧸ I) ⊗ₜ[A] D S A f)) = grad p f := by
    ext i
    simp only [b, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
      mvPolynomialBasis_repr_apply, ← Algebra.algebraMap_eq_smul_one]
    rfl
  have he : T.ker.map b.equivFun.toLinearMap =
      Submodule.span ℂ (grad p '' (I : Set A)) := by
    rw [show T.ker = L.ker.baseChange ℂ from ker_baseChange_surjective L hs,
      Submodule.baseChange_eq_span, Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨f, hf, rfl⟩ := (mem_ker_iff x).mp hx
      exact ⟨f, hf, (hb f).symm⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨_, ⟨_, (mem_ker_iff _).mpr ⟨f, hf, rfl⟩, rfl⟩, hb f⟩
  have hfin := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ht, finrank_top, Module.finrank_eq_card_basis b,
    Fintype.card_fin, finrank_fibre q Ω[A ⧸ I⁄S]] at hfin
  rw [← he, b.equivFun.finrank_map_eq]
  exact hfin

end UniformSkoda.Reduction.PolynomialGradient
