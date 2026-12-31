module

public import UniformSkoda.Forms.OriginalOverlap
import Mathlib.Tactic

/-!
# From the algebraic volume form to the cleared equations

Li, §1, (1)–(2), and §3.1. The initial canonical trivialization is
given on the smooth punctured family in its original homogeneous
coordinates. Pullback by the affine ring equivalences transports its
local generators and their compatibility to the localized numerators.
No extension or choice of a trivialization on the central fibre is needed.
-/

public section

noncomputable section

namespace UniformSkoda

/-- A generator of algebraic forms is carried to a generator by every
isomorphism of complex algebras. -/
theorem pullForm_generates {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) {n : ℕ} {η : ⋀[A]^n Ω[A⁄ℂ]}
    (hη : Submodule.span A {η} = ⊤) :
    Submodule.span B {pullForm e.toAlgHom n η} = ⊤ := by
  apply top_unique
  intro ζ _
  have hz : pullForm e.symm.toAlgHom n ζ ∈ Submodule.span A {η} := by
    rw [hη]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hz
  refine Submodule.mem_span_singleton.mpr ⟨e a, ?_⟩
  have he : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id ℂ B :=
    AlgHom.ext fun b => e.apply_symm_apply b
  calc
    _ = pullForm e.toAlgHom n (a • η) := (pullForm_smul _ _ _).symm
    _ = ζ := by rw [ha, pullForm_comp, he, pullForm_id]

namespace Reduction.Projective.AlgebraicFamily

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k n : ℕ}

/-- A trivialization of the algebraic canonical bundle on the original
punctured projective family. Each local generator is a top exterior form
in the corresponding affine coordinate ring, and the two restrictions
to any common affine patch agree. -/
structure Trivialization (F : AlgebraicFamily s d k) (n : ℕ) where
  /-- The algebraic top form in the normalized affine coordinates. -/
  form : ∀ i, ⋀[patchRing F.polynomial i]^n Ω[patchRing F.polynomial i⁄ℂ]
  /-- Each local section generates the module of top forms. -/
  generates : ∀ i, Submodule.span (patchRing F.polynomial i) {form i} = ⊤
  /-- Equality of sections on the intersection of two affine patches. -/
  overlap : ∀ i j, pullForm (Overlap.incl F.polynomial i j false) n (form i) =
    pullForm (Overlap.incl F.polynomial i j true) n (form j)

namespace Trivialization

variable {F : AlgebraicFamily s d k} (η : F.Trivialization n)

/-- Transport the original algebraic form to the punctured affine
charts of the equations with denominators cleared. -/
@[expose] def toTopForm : TopForm F.numerator s n where
  form i := pullForm (F.patchEquiv i).symm.toAlgHom n (η.form i)
  generates i := pullForm_generates (F.patchEquiv i).symm (η.generates i)
  overlap i j := by
    have h (b : Bool) : pullForm (F.overlapMap i j) n
        (pullForm (Overlap.incl F.polynomial i j b) n (η.form (Overlap.idx i j b))) =
        pullForm (Overlap.restriction F.numerator i j b s) n
          (pullForm (F.patchEquiv (Overlap.idx i j b)).symm.toAlgHom n
            (η.form (Overlap.idx i j b))) := by
      rw [pullForm_comp, pullForm_comp, F.overlapMap_comp_incl]
    exact (h false).symm.trans
      ((congrArg (pullForm (F.overlapMap i j) n) (η.overlap i j)).trans (h true))

/-- Applying the inverse equivalence to a transported generator returns
the original form in the chosen affine coordinates. -/
theorem recover_form (i : Fin d) :
    pullForm (F.patchEquiv i).toAlgHom n (η.toTopForm.form i) = η.form i := by
  have he : (F.patchEquiv i).toAlgHom.comp (F.patchEquiv i).symm.toAlgHom = AlgHom.id ℂ _ :=
    AlgHom.ext fun x => (F.patchEquiv i).apply_symm_apply x
  change pullForm _ n (pullForm _ n (η.form i)) = _
  rw [pullForm_comp, he, pullForm_id]

end Trivialization

end Reduction.Projective.AlgebraicFamily
end UniformSkoda
