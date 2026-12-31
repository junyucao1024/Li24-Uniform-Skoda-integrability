module

public import UniformSkoda.Embedded.OverlapEquiv

/-!
# Gluing canonical generators by localization

Li §1, (1)–(2). A family of generators of the exterior powers of the
Kähler modules glues exactly when the two forms agree after restriction
to the localized rings of the standard intersections. The equivalence
preserves the affine forms themselves, so their evaluations agree in
every projective parametrization.
-/

public section
noncomputable section

namespace UniformSkoda

/-- An algebra equivalence induces mutually inverse pullbacks on exterior
forms of any degree, with no smoothness assumption. -/
@[expose] def pullFormEquiv {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (n : ℕ) :
    (⋀[A]^n Ω[A⁄ℂ]) ≃ (⋀[B]^n Ω[B⁄ℂ]) where
  toFun := pullForm e.toAlgHom n
  invFun := pullForm e.symm.toAlgHom n
  left_inv η := by
    have he : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id ℂ A :=
      AlgHom.ext fun x => e.symm_apply_apply x
    rw [pullForm_comp, he, pullForm_id]
  right_inv η := by
    have he : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id ℂ B :=
      AlgHom.ext fun x => e.apply_symm_apply x
    rw [pullForm_comp, he, pullForm_id]

namespace Embedded

variable {T : Type*} [CommRing T] [Algebra ℂ T] {d n : ℕ} {J : Patches T d}

/-- The usual gluing condition on a principal open is equivalent to
equality in the two-block presentation of the overlap. -/
theorem Compatible.overlap_iff (hJ : Compatible J) (i j : Fin d)
    (η : ⋀[Ring J i]^n Ω[Ring J i⁄ℂ]) (ξ : ⋀[Ring J j]^n Ω[Ring J j⁄ℂ]) :
    pullForm (restrict J i j false) n η = pullForm (restrict J i j true) n ξ ↔
      pullForm (switchPatch hJ j i) n η = pullForm (localize J j i) n ξ := by
  have hinj : Function.Injective (pullForm (hJ.overlapEquiv i j).toAlgHom n) :=
    (pullFormEquiv (hJ.overlapEquiv i j) n).injective
  erw [← hinj.eq_iff, pullForm_comp, pullForm_comp, hJ.overlapEquiv_first, hJ.overlapEquiv_second]
  rfl

/-- A trivialization presented on the original affine opens, with
gluing verified directly in the standard localizations. -/
structure LocalizedGenerator (hJ : Compatible J) (n : ℕ) where
  form : ∀ i, ⋀[Ring J i]^n Ω[Ring J i⁄ℂ]
  generates : ∀ i, Submodule.span (Ring J i) {form i} = ⊤
  overlap : ∀ i j, pullForm (switchPatch hJ j i) n (form i) =
    pullForm (localize J j i) n (form j)

/-- The two descriptions of a generator use literally the same forms
and differ only in the proof of compatibility. -/
@[expose] def Compatible.generatorEquiv (hJ : Compatible J) (n : ℕ) :
    LocalizedGenerator hJ n ≃ Generator J n where
  toFun η := ⟨η.form, η.generates, fun i j => (hJ.overlap_iff i j _ _).mpr (η.overlap i j)⟩
  invFun η := ⟨η.form, η.generates, fun i j => (hJ.overlap_iff i j _ _).mp (η.overlap i j)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem Compatible.generatorEquiv_form (hJ : Compatible J) (η : LocalizedGenerator hJ n) :
    (hJ.generatorEquiv n η).form = η.form := rfl

@[simp] theorem Compatible.generatorEquiv_symm_form (hJ : Compatible J) (η : Generator J n) :
    ((hJ.generatorEquiv n).symm η).form = η.form := rfl

theorem Compatible.nonempty_generator_iff (hJ : Compatible J) (n : ℕ) :
    Nonempty (Generator J n) ↔ Nonempty (LocalizedGenerator hJ n) :=
  (hJ.generatorEquiv n).symm.nonempty_congr

open Reduction.Projective

/-- For a family given by homogeneous equations, the same local
criterion is equivalent to the original canonical trivialization. -/
@[expose] def localizedTrivializationEquiv {R : Type*} [CommRing R] [Algebra ℂ R] {s : R}
    {k : ℕ} (F : AlgebraicFamily s d k) (n : ℕ) :
    LocalizedGenerator (compatible_patchIdeal F.polynomial F.degree F.homogeneous) n ≃
      F.Trivialization n :=
  ((compatible_patchIdeal F.polynomial F.degree F.homogeneous).generatorEquiv n).trans
    (generatorsEquiv F)

end Embedded
end UniformSkoda
