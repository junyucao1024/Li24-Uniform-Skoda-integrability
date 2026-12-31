module

public import UniformSkoda.Forms.PatchEquiv
public import UniformSkoda.Forms.Overlap
import Mathlib.Tactic

/-!
# Comparing the two presentations of the overlap

Li, (1)–(2), §3.1. Each normalized affine tuple on the original family
can be evaluated in the overlap of the cleared model after localization.
The two evaluations agree on the common base by the universal property
of localization. Their combined evaluation annihilates both systems of
equations and the collinearity minors. This gives a map of overlap rings
commuting with the two affine restrictions.
-/

public section

noncomputable section

open Set MvPolynomial

namespace UniformSkoda.Reduction.Projective.AlgebraicFamily

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k : ℕ}
    (F : AlgebraicFamily s d k) (i j : Fin d)

open Overlap

private def originalBlock (b : Bool) :
    MvPolynomial (Fin d) (Localization.Away s) →ₐ[ℂ] Away F.numerator i j s :=
  (restriction F.numerator i j b s).comp
    ((F.patchEquiv (idx i j b)).symm.toAlgHom.comp (patchMap F.polynomial (idx i j b)))

private theorem originalBlock_base (b : Bool) (r : R) :
    F.originalBlock i j b (C (algebraMap R (Localization.Away s) r)) =
      algebraMap _ _ (proj F.numerator i j (C r)) := by
  rw [originalBlock, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    patchEquiv_symm_C, restriction_apply, incl_patchMap, block_C]

private theorem originalBlock_C (b : Bool) (a : Localization.Away s) :
    F.originalBlock i j false (C a) = F.originalBlock i j b (C a) := by
  have he : (F.originalBlock i j false).toRingHom.comp C =
      (F.originalBlock i j b).toRingHom.comp C := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply RingHom.ext
    intro r
    exact (F.originalBlock_base i j false r).trans (F.originalBlock_base i j b r).symm
  exact DFunLike.congr_fun he a

private theorem originalBlock_X (b : Bool) (l : Fin d) :
    F.originalBlock i j b (X l) = algebraMap _ _ (proj F.numerator i j (X (b, l))) := by
  rw [originalBlock, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    patchEquiv_symm_X, restriction_apply, incl_patchMap, block_X]

private def originalSubstitution :
    Poly (Localization.Away s) d →ₐ[ℂ] Away F.numerator i j s :=
  AlgHom.mk' (eval₂Hom ((F.originalBlock i j false).toRingHom.comp C)
    (fun l : Bool × Fin d => F.originalBlock i j l.1 (X l.2))) fun c P => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_apply, eval₂Hom_C]
      exact congrArg (· * _) ((F.originalBlock i j false).commutes c)

private theorem originalSubstitution_C (a : Localization.Away s) :
    F.originalSubstitution i j (C a) = F.originalBlock i j false (C a) :=
  eval₂Hom_C ((F.originalBlock i j false).toRingHom.comp C)
    (fun l : Bool × Fin d => F.originalBlock i j l.1 (X l.2)) _

private theorem originalSubstitution_X (b : Bool) (l : Fin d) :
    F.originalSubstitution i j (X (b, l)) = F.originalBlock i j b (X l) :=
  eval₂Hom_X' ((F.originalBlock i j false).toRingHom.comp C)
    (fun l : Bool × Fin d => F.originalBlock i j l.1 (X l.2)) _

private theorem originalSubstitution_block (b : Bool)
    (P : MvPolynomial (Fin d) (Localization.Away s)) :
    F.originalSubstitution i j (block b P) = F.originalBlock i j b P := by
  have he : ((F.originalSubstitution i j).comp (block b)).toRingHom =
      (F.originalBlock i j b).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change F.originalSubstitution i j (block b (C a)) = F.originalBlock i j b (C a)
      rw [block_C, originalSubstitution_C, originalBlock_C]
    · intro l
      change F.originalSubstitution i j (block b (X l)) = F.originalBlock i j b (X l)
      rw [block_X, originalSubstitution_X]
  exact DFunLike.congr_fun he P

private theorem originalSubstitution_minor (l : Fin d × Fin d) :
    F.originalSubstitution i j (minor l) = 0 := by
  have hm : proj F.numerator i j (minor l) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (mem_range_self l)))
  simp only [minor, map_sub, map_mul, originalSubstitution_X, originalBlock_X]
  simp only [← map_mul, ← map_sub]
  exact (congrArg (algebraMap _ (Away F.numerator i j s)) hm).trans (map_zero _)

private theorem originalSubstitution_le_ker :
    ideal F.polynomial i j ≤ RingHom.ker (F.originalSubstitution i j).toRingHom := by
  apply Ideal.span_le.mpr
  intro P hP
  change F.originalSubstitution i j P = 0
  rcases hP with hP | ⟨l, rfl⟩
  · obtain ⟨b, g, hg, rfl⟩ := mem_iUnion.mp hP
    have hz : patchMap F.polynomial (idx i j b) g = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hg
    rw [originalSubstitution_block, originalBlock, AlgHom.comp_apply, AlgHom.comp_apply,
      hz, map_zero, map_zero]
  · exact F.originalSubstitution_minor i j l

/-- Restrict regular functions on the original overlap to the localized
overlap of the cleared model. -/
def overlapMap : Overlap.Ring F.polynomial i j →ₐ[ℂ] Away F.numerator i j s :=
  Ideal.Quotient.liftₐ _ (F.originalSubstitution i j)
    fun _ h => F.originalSubstitution_le_ker i j h

/-- The square of patch and overlap restriction maps commutes for
either of the two affine charts. -/
theorem overlapMap_comp_incl (b : Bool) :
    (F.overlapMap i j).comp (incl F.polynomial i j b) =
      (restriction F.numerator i j b s).comp (F.patchEquiv (idx i j b)).symm.toAlgHom := by
  apply AlgHom.ext
  intro r
  obtain ⟨P, rfl⟩ := patchMap_surjective F.polynomial (idx i j b) r
  rw [AlgHom.comp_apply, incl_patchMap]
  exact F.originalSubstitution_block i j b P

end UniformSkoda.Reduction.Projective.AlgebraicFamily
