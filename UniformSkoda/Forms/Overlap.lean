module

public import UniformSkoda.Forms.Restriction
public import UniformSkoda.Reduction.AffinePatch
import Mathlib.Tactic

/-!
# Algebraic overlaps of normalized affine charts

For a pair of homogeneous coordinate indices use two tuples of variables,
each satisfying the projective equations with its selected entry set to
one. Vanishing of the two-by-two minors says that the tuples represent
the same projective point. This presentation keeps the two restrictions
symmetric and makes the comparison of their differentials polynomial.
Only the common base parameter needs to be inverted afterwards.
-/

public section
noncomputable section

open Set MvPolynomial

namespace UniformSkoda.Reduction.Projective

variable {R : Type*} [CommRing R] [Algebra ℂ R] {d k : ℕ}

/-- Coordinate ring of a punctured affine patch. -/
abbrev patchAway (Q : Fin k → MvPolynomial (Fin d) R) (s : R) (i : Fin d) :=
  Localization.Away (patchParameter Q i s)

namespace Overlap

/-- The two normalization indices. -/
@[expose] def idx (i j : Fin d) (b : Bool) : Fin d := if b then j else i

/-- Polynomial ring with two independent tuples of coordinates. -/
abbrev Poly (R : Type*) [CommRing R] (d : ℕ) := MvPolynomial (Bool × Fin d) R

/-- Inclusion of a polynomial into one of the two blocks. -/
@[expose] def block (b : Bool) : MvPolynomial (Fin d) R →ₐ[ℂ] Poly R d :=
  (rename (fun l => (b, l))).restrictScalars ℂ

@[simp] theorem block_C (b : Bool) (r : R) :
    block b (C r) = (C r : Poly R d) :=
  rename_C _ _

@[simp] theorem block_X (b : Bool) (l : Fin d) :
    block b (X l) = (X (b, l) : Poly R d) :=
  rename_X _ _

/-- The equations cutting out pairs of collinear representatives. -/
@[expose] def minor (l : Fin d × Fin d) : Poly R d :=
  X (false, l.1) * X (true, l.2) - X (false, l.2) * X (true, l.1)

variable (Q : Fin k → MvPolynomial (Fin d) R) (i j : Fin d)

/-- Both sets of affine equations and the rank-one relations. -/
@[expose] def ideal : Ideal (Poly R d) :=
  Ideal.span ((⋃ b, block b '' (patchIdeal Q (idx i j b) : Set _)) ∪ range minor)

/-- Affine intersection before the base parameter is inverted. -/
abbrev Ring := Poly R d ⧸ ideal Q i j

/-- The polynomial presentation of the intersection. -/
@[expose] def proj : Poly R d →ₐ[ℂ] Ring Q i j := Ideal.Quotient.mkₐ ℂ _

theorem proj_surjective : Function.Surjective (proj Q i j) :=
  Ideal.Quotient.mkₐ_surjective _ _

/-- The regular base function on both blocks. -/
@[expose] def base (s : R) : Ring Q i j := proj Q i j (C s)

/-- Coordinate ring of the intersection on the punctured family. -/
abbrev Away (s : R) := Localization.Away (base Q i j s)

theorem proj_block_zero (b : Bool) (g : MvPolynomial (Fin d) R)
    (hg : g ∈ patchIdeal Q (idx i j b)) :
    proj Q i j (block b g) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Or.inl (mem_iUnion.mpr ⟨b, g, hg, rfl⟩)))

/-- Restriction from one affine coordinate ring. -/
@[expose] def incl (b : Bool) : patchRing Q (idx i j b) →ₐ[ℂ] Ring Q i j :=
  Ideal.Quotient.liftₐ _ ((proj Q i j).comp (block b)) (proj_block_zero Q i j b)

theorem incl_patchMap (b : Bool) (g : MvPolynomial (Fin d) R) :
    incl Q i j b (patchMap Q (idx i j b) g) = proj Q i j (block b g) :=
  DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp _ ((proj Q i j).comp (block b))
    (proj_block_zero Q i j b)) g

theorem incl_base (b : Bool) (s : R) :
    incl Q i j b (patchParameter Q (idx i j b) s) = base Q i j s := by
  rw [patchParameter, incl_patchMap, block_C, base]

theorem isUnit_base (b : Bool) (s : R) :
    IsUnit (((IsScalarTower.toAlgHom ℂ (Ring Q i j) (Away Q i j s)).comp (incl Q i j b))
      (patchParameter Q (idx i j b) s)) := by
  rw [AlgHom.comp_apply, incl_base]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- Restriction to the overlap after inverting the common parameter. -/
@[expose] def restriction (b : Bool) (s : R) :
    patchAway Q s (idx i j b) →ₐ[ℂ] Away Q i j s :=
  IsLocalization.Away.liftAlgHom _ (isUnit_base Q i j b s)

theorem restriction_apply (b : Bool) (s : R) (g : patchRing Q (idx i j b)) :
    restriction Q i j b s (algebraMap _ (patchAway Q s (idx i j b)) g) =
      algebraMap _ (Away Q i j s) (incl Q i j b g) := by
  rw [restriction, IsLocalization.Away.liftAlgHom_apply]
  exact IsLocalization.Away.lift_eq _ (g :=
    ((IsScalarTower.toAlgHom ℂ (Ring Q i j) (Away Q i j s)).comp (incl Q i j b)).toRingHom)
    (isUnit_base Q i j b s) g

/-- The two normalized tuples are related by an invertible scalar.
This follows from a single rank-one minor. -/
theorem units (s : R) :
    let f := algebraMap (Ring Q i j) (Away Q i j s)
    f (proj Q i j (X (false, j))) * f (proj Q i j (X (true, i))) = 1 := by
  have hi : proj Q i j (X (false, i)) = 1 := by
    rw [← block_X, ← incl_patchMap]
    exact (congrArg (incl Q i j false) (patchMap_X Q i)).trans (map_one _)
  have hj : proj Q i j (X (true, j)) = 1 := by
    rw [← block_X, ← incl_patchMap]
    exact (congrArg (incl Q i j true) (patchMap_X Q j)).trans (map_one _)
  have he : proj Q i j (minor (j, i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (mem_range_self _)))
  simp only [minor, map_sub, map_mul, hi, hj, one_mul, sub_eq_zero] at he
  dsimp only
  rw [← map_mul, he, map_one]

/-- Compatibility with differential pullback at the level of expressions. -/
theorem pull_value (b : Bool) (s : R) {n : ℕ}
    (P : AlgebraicPatch (MvPolynomial (Fin d) R) n) :
    pullForm (restriction Q i j b s) n
        (P.value (patchParameter Q (idx i j b) s) (patchMap Q (idx i j b))) =
      (P.map (block b)).value (base Q i j s) (proj Q i j) := by
  apply AlgebraicPatch.pull_value
  · rw [restriction_apply, incl_base]
  · intro r
    rw [restriction_apply, incl_patchMap]

end Overlap

/-- A trivialization of the algebraic canonical bundle on the punctured
projective family. Each affine top form generates the exterior power of
Kähler differentials. The restrictions agree on every pairwise overlap. -/
structure TopForm (Q : Fin k → MvPolynomial (Fin d) R) (s : R) (n : ℕ) where
  /-- Local algebraic sections. -/
  form : ∀ i, ⋀[patchAway Q s i]^n Ω[patchAway Q s i⁄ℂ]
  generates : ∀ i, Submodule.span (patchAway Q s i) {form i} = ⊤
  overlap : ∀ i j, pullForm (Overlap.restriction Q i j false s) n (form i) =
    pullForm (Overlap.restriction Q i j true s) n (form j)

end UniformSkoda.Reduction.Projective
