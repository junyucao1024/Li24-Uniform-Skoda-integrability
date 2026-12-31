module

public import UniformSkoda.Reduction.CotangentRank
public import UniformSkoda.Reduction.AffinePatch
public import UniformSkoda.Reduction.RelativeJacobian

/-!
# Smooth projective morphisms and the affine Jacobian criterion

In the patch `Xᵢ = 1` the equation cutting out that slice contributes
one independent gradient. Projection away from the `i`-th column therefore
reduces the rank by one. The cotangent rank formula then supplies a
basis of the required number of rows from the original equations.
Their local generation property follows from the conormal splitting.

This proves the analytic Jacobian condition directly from algebraic
smoothness on the affine patches and the relative dimension there.
-/

public section
noncomputable section

open Set MvPolynomial KaehlerDifferential

namespace UniformSkoda.Reduction

namespace PolynomialGradient

variable {d k c : ℕ}

private def dropCoordinate (i : Fin d) : (Fin d → ℂ) →ₗ[ℂ] ({l : Fin d // l ≠ i} → ℂ) :=
  LinearMap.funLeft ℂ ℂ Subtype.val

private theorem ker_dropCoordinate (i : Fin d) :
    (dropCoordinate i).ker = ℂ ∙ (Pi.single i 1 : Fin d → ℂ) := by
  apply le_antisymm
  · intro v hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨v i, ?_⟩
    funext l
    by_cases h : l = i
    · simp [h]
    · have h0 : v l = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨l, h⟩
      simp [h, h0]
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    ext l
    simp [dropCoordinate, l.property]

private theorem finrank_dropCoordinate (i : Fin d) (V : Submodule ℂ (Fin d → ℂ))
    (h : (dropCoordinate i).ker ≤ V) :
    Module.finrank ℂ (V.map (dropCoordinate i)) + 1 = Module.finrank ℂ V := by
  have hn := ((dropCoordinate i).comp V.subtype).finrank_range_add_finrank_ker
  have he : (Pi.single i 1 : Fin d → ℂ) ≠ 0 := by
    intro hh
    simpa using congrFun hh i
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_eq, Submodule.range_subtype,
    inf_eq_right.mpr h, ker_dropCoordinate, finrank_span_singleton he] at hn
  exact hn

private theorem exists_basis_rows {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : Fin k → V) (hd : Module.finrank ℂ (Submodule.span ℂ (range v)) = c) :
    ∃ σ : Fin c ↪ Fin k, LinearIndependent ℂ (v ∘ σ) ∧
      Submodule.span ℂ (range (v ∘ σ)) = Submodule.span ℂ (range v) := by
  obtain ⟨κ, a, ha, hs, hli⟩ := exists_linearIndependent' ℂ v
  let := Fintype.ofInjective a ha
  have hc : Fintype.card κ = c := by rw [← finrank_span_eq_card hli, hs, hd]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, hli.comp e e.injective, ?_⟩
  change Submodule.span ℂ (range ((v ∘ a) ∘ e)) = _
  rw [e.surjective.range_comp, hs]

variable {S : Type*} [CommRing S] [Algebra ℂ S]

local notation "A" => MvPolynomial (Fin d) S

private theorem grad_X_sub_one (p : ComplexPoint A) (i : Fin d) :
    grad p (X i - 1) = Pi.single i 1 := by
  ext l
  by_cases h : l = i
  · simp [grad, h]
  · simp [grad, h, pderiv_X_of_ne (Ne.symm h)]

open Projective

private theorem projected_span (p : ComplexPoint A) (P : Fin k → A) (i : Fin d)
    (hp : patchIdeal P i ≤ RingHom.ker p.toRingHom) :
    (Submodule.span ℂ (grad p '' (patchIdeal P i : Set A))).map (dropCoordinate i) =
      Submodule.span ℂ (range (dropCoordinate i ∘ grad p ∘ P)) := by
  have he : dropCoordinate i (Pi.single i 1) = 0 := by
    rw [← LinearMap.mem_ker, ker_dropCoordinate]
    exact Submodule.mem_span_singleton_self _
  rw [patchIdeal, grad_span p _ hp, image_union, image_singleton, grad_X_sub_one,
    Submodule.span_union, Submodule.map_sup, Submodule.map_span, Submodule.map_span,
    image_singleton, he, Submodule.span_zero_singleton, sup_bot_eq, range_comp, range_comp]

private theorem ker_le_span (p : ComplexPoint A) (P : Fin k → A) (i : Fin d) :
    (dropCoordinate i).ker ≤ Submodule.span ℂ (grad p '' (patchIdeal P i : Set A)) := by
  rw [ker_dropCoordinate, Submodule.span_singleton_le_iff_mem]
  exact Submodule.subset_span ⟨X i - 1, Ideal.subset_span (Or.inr rfl), grad_X_sub_one p i⟩

/-- For a normalized affine polynomial patch, smoothness and dimension
supply a subsystem generating the ideal locally and having independent
relative derivatives in the remaining variables. -/
theorem exists_jacobian_rows (p : ComplexPoint A) (P : Fin k → A) (i : Fin d)
    [Algebra.Smooth S (patchRing P i)] {n : ℕ} (hd : n + 1 + c = d)
    (hr : ∀ q : ComplexPoint (patchRing P i), Module.rankAtStalk Ω[patchRing P i⁄S] q.prime = n)
    (hp : patchIdeal P i ≤ RingHom.ker p.toRingHom) :
    ∃ σ : Fin c ↪ Fin k,
      LinearIndependent ℂ (fun a => fun l : {l : Fin d // l ≠ i} =>
        p (pderiv l.val (P (σ a)))) ∧
      ∃ r : A, p r ≠ 0 ∧ ∀ j, r * P j ∈ patchIdeal (P ∘ σ) i := by
  let q : ComplexPoint (patchRing P i) :=
    Ideal.Quotient.liftₐ _ p (fun _ hx => hp hx)
  have hq : q.comp (Ideal.Quotient.mkₐ ℂ (patchIdeal P i)) = p :=
    Ideal.Quotient.liftₐ_comp _ p (fun _ hx => hp hx)
  have hn := finrank_grad_span (patchIdeal P i) q
  rw [hq, hr q] at hn
  have hdim := finrank_dropCoordinate i _ (ker_le_span p P i)
  rw [projected_span p P i hp] at hdim
  obtain ⟨σ, hli, he⟩ := exists_basis_rows (c := c)
    (dropCoordinate i ∘ grad p ∘ P) (by omega)
  have hsub : patchIdeal (P ∘ σ) i ≤ patchIdeal P i := by
    apply Ideal.span_mono
    exact union_subset_union (range_comp_subset_range _ _) Subset.rfl
  have hspan : Submodule.span ℂ (grad p '' (patchIdeal P i : Set A)) =
      Submodule.span ℂ (grad p '' (patchIdeal (P ∘ σ) i : Set A)) := by
    have hmap : (Submodule.span ℂ (grad p '' (patchIdeal P i : Set A))).map (dropCoordinate i) =
        (Submodule.span ℂ (grad p '' (patchIdeal (P ∘ σ) i : Set A))).map (dropCoordinate i) := by
      rw [projected_span p P i hp, projected_span p _ i (hsub.trans hp)]
      exact he.symm
    have h := congrArg (Submodule.comap (dropCoordinate i)) hmap
    rwa [Submodule.comap_map_eq, Submodule.comap_map_eq,
      sup_eq_left.mpr (ker_le_span p P i), sup_eq_left.mpr (ker_le_span p (P ∘ σ) i)] at h
  have hfg : (patchIdeal P i).FG :=
    Submodule.fg_span ((finite_range P).union (finite_singleton (X i - 1)))
  obtain ⟨r, hr, hg⟩ := exists_local_generator p hfg hp hsub hspan.le
  exact ⟨σ, hli, r, hr, fun j => hg _ (Ideal.subset_span (Or.inl ⟨j, rfl⟩))⟩

end PolynomialGradient

namespace Projective.AlgebraicFamily

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k c n : ℕ}
    (F : AlgebraicFamily s d k)

/-- On a smooth family of relative dimension `n`, the algebraic
Jacobian condition follows on all the standard affine patches. -/
theorem submersive_of_smooth (hd : n + 1 + c = d)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n) :
    F.Submersive c := by
  intro q i w hi hw
  have := hs i
  apply PolynomialGradient.exists_jacobian_rows (q.polynomialPoint w) F.polynomial i hd (hr i)
  apply Ideal.span_le.mpr
  intro g hg
  change q.polynomialPoint w g = 0
  rcases hg with ⟨j, rfl⟩ | rfl
  · exact hw j
  · rw [map_sub, ComplexPoint.polynomialPoint_X, hi, map_one, sub_self]

/-- Direct application to the holomorphic equations used for the
resolution, with no analytic Jacobian assumption. -/
theorem jacobianCondition_of_smooth (A : CurveChart s) (hd : n + 1 + c = d)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n) :
    (F.equations A).JacobianCondition c :=
  F.jacobianCondition A (F.submersive_of_smooth hd hs hr)

end Projective.AlgebraicFamily

end UniformSkoda.Reduction
