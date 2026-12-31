module

public import UniformSkoda.Proj.GlobalFormSections
public import UniformSkoda.Proj.Dimension
public import UniformSkoda.Punctured.Graph
public import Mathlib.RingTheory.LocalProperties.Invertible
import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# A generating absolute top form trivializes the canonical module

The cotangent module of a smooth affine chart is finite projective of
the stated relative rank. Its top exterior power is therefore invertible.
A generator gives a surjective linear map between invertible modules,
hence a basis. The total space over a smooth punctured curve has the
absolute dimension used in Li §1.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open UniformSkoda.ProjectiveScheme UniformSkoda.Punctured UniformSkoda.Reduction
open scoped TensorProduct

namespace UniformSkoda.Canonical

variable {d : ℕ}

/-- Top exterior powers of finite flat modules of constant rank are invertible. -/
theorem invertible_exteriorPower {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M]
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = d) :
    Module.Invertible R (⋀[R]^d M) := by
  apply Module.Invertible.of_localized_maximal
  intro m hm
  let S := Localization.AtPrime m
  have : Module.Free S (S ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  have hd : Module.finrank S (S ⊗[R] M) = d :=
    (Module.rankAtStalk_eq_finrank_tensorProduct ⟨m, inferInstance⟩).symm.trans (hr _)
  have hone : Module.finrank S (⋀[S]^d (S ⊗[R] M)) = 1 := by
    rw [exteriorPower.finrank_eq, hd, Nat.choose_self]
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hone
  exact Module.Invertible.congr
    (e.trans ((exteriorPower.baseChangeEquiv R M S d).symm.trans
      (LocalizedModule.equivTensorProduct m.primeCompl (⋀[R]^d M)).symm))

attribute [local instance] affineSectionAlgebra

variable {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) [SmoothOfRelativeDimension d π]

/-- Smoothness and the absolute cotangent rank on every affine open. -/
theorem smooth_affineSections (U : X.affineOpens) :
    Algebra.Smooth ℂ (AffineSections π U) ∧
      ∀ p : PrimeSpectrum (AffineSections π U),
        Module.rankAtStalk Ω[AffineSections π U⁄ℂ] p = d := by
  apply smooth_dimension_of_spec
  change SmoothOfRelativeDimension d (Spec.map (affineScalars π U))
  rw [spec_affineScalars]
  have : IsOpenImmersion U.property.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.property
  simpa only [zero_add] using smoothOfRelativeDimension_comp 0 d U.property.fromSpec π

theorem rank_affineSections (U : X.affineOpens) (p : PrimeSpectrum (AffineSections π U)) :
    Module.rankAtStalk Ω[AffineSections π U⁄ℂ] p = d :=
  (smooth_affineSections (d := d) π U).2 p

/-- The canonical module is invertible even before a global generator is chosen. -/
theorem invertible_forms (U : X.affineOpens) :
    Module.Invertible (AffineSections π U) (⋀[AffineSections π U]^d Ω[AffineSections π U⁄ℂ]) := by
  obtain ⟨hs, hr⟩ := smooth_affineSections (d := d) π U
  exact invertible_exteriorPower hr

/-- A generating absolute top form is a basis on every affine open. -/
theorem bijective_smul (η : GlobalGenerator π d) (U : X.affineOpens) :
    Function.Bijective (fun f : AffineSections π U => f • η.form U) := by
  have := invertible_forms (d := d) π U
  apply Module.Invertible.bijective_of_surjective
    (f := LinearMap.toSpanSingleton (AffineSections π U) _ (η.form U))
  exact LinearMap.range_eq_top.mp ((LinearMap.range_toSpanSingleton _).trans (η.generates U))

/-- The trivialization induced by the chosen top form on an affine open. -/
@[expose] def formEquiv (η : GlobalGenerator π d) (U : X.affineOpens) :
    AffineSections π U ≃ₗ[AffineSections π U] (⋀[AffineSections π U]^d Ω[AffineSections π U⁄ℂ]) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (η.form U)) (bijective_smul π η U)

theorem formEquiv_apply (η : GlobalGenerator π d) (U : X.affineOpens) (f : AffineSections π U) :
    formEquiv π η U f = f • η.form U := rfl

/-- The affine trivializations agree under restriction along arbitrary affine inclusions. -/
theorem formEquiv_restrict (η : GlobalGenerator π d) {U V : X.affineOpens} (h : V ≤ U)
    (f : AffineSections π U) :
    pullForm (affineRestriction π h) d (formEquiv π η U f) =
      formEquiv π η V (affineRestriction π h f) := by
  rw [formEquiv_apply, pullForm_smul, η.restrict_form, formEquiv_apply]

/-- Coordinates of top forms in the chosen basis restrict as regular functions. -/
theorem formEquiv_symm_restrict (η : GlobalGenerator π d) {U V : X.affineOpens} (h : V ≤ U)
    (ω : ⋀[AffineSections π U]^d Ω[AffineSections π U⁄ℂ]) :
    (formEquiv π η V).symm (pullForm (affineRestriction π h) d ω) =
      affineRestriction π h ((formEquiv π η U).symm ω) := by
  apply (formEquiv π η V).injective
  rw [LinearEquiv.apply_symm_apply, ← formEquiv_restrict, LinearEquiv.apply_symm_apply]

/-- Li's absolute canonical form has degree `n + 1` on a smooth family
of relative dimension `n` over an open subset of a smooth complex curve. -/
theorem smooth_complexBase {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {n : ℕ} (π : Z ⟶ (curve p).toScheme)
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n π] :
    SmoothOfRelativeDimension (n + 1) (complexBase π) := by
  have : SmoothOfRelativeDimension n (affineBase π) :=
    smoothOfRelativeDimension_comp n 0 π (curve p).ι
  exact smoothOfRelativeDimension_comp n 1 (affineBase π)
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))

end UniformSkoda.Canonical
