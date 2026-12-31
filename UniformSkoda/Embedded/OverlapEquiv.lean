module

public import UniformSkoda.Embedded.Overlap

/-!
# The overlap ring is the standard localization

For any compatible system of affine ideals, evaluation of the two
normalized tuples induces an isomorphism to the localized patch ring.
The inverse sends the reciprocal coordinate to the cross-coordinate
in the first tuple. This proves the two restriction formulas without
selecting global defining equations.
-/

public section
noncomputable section

open Set MvPolynomial
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Embedded

variable {T : Type*} [CommRing T] [Algebra ℂ T] {d : ℕ} (J : Patches T d) (i j : Fin d)

/-- Evaluate the second tuple directly and the first by rescaling. -/
private def pairEval : Overlap.Poly T d →ₐ[ℂ] Intersection J j i :=
  (aeval (R := T) (fun x : Bool × Fin d =>
    if x.1 then inclusion J j i (X x.2) else changePatch J j i (X x.2))).restrictScalars ℂ

private theorem pairEval_C (r : T) :
    pairEval J i j (C r) = inclusion J j i (C r) := by
  rw [pairEval, AlgHom.restrictScalars_apply, aeval_C, inclusion_C]

private theorem pairEval_X_false (l : Fin d) :
    pairEval J i j (X (false, l)) = changePatch J j i (X l) := by
  rw [pairEval, AlgHom.restrictScalars_apply, aeval_X]
  rfl

private theorem pairEval_X_true (l : Fin d) :
    pairEval J i j (X (true, l)) = inclusion J j i (X l) := by
  rw [pairEval, AlgHom.restrictScalars_apply, aeval_X]
  rfl

private theorem pairEval_false (P : MvPolynomial (Fin d) T) :
    pairEval J i j (Overlap.block false P) = changePatch J j i P := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [Overlap.block_C, pairEval_C, changePatch_C]
  | add _ _ hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X _ l hp => rw [map_mul, map_mul, map_mul, hp, Overlap.block_X, pairEval_X_false]

private theorem pairEval_true (P : MvPolynomial (Fin d) T) :
    pairEval J i j (Overlap.block true P) = inclusion J j i P := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [Overlap.block_C, pairEval_C]
  | add _ _ hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X _ l hp => rw [map_mul, map_mul, map_mul, hp, Overlap.block_X, pairEval_X_true]

namespace Compatible

variable {J} (hJ : Compatible J) (i j : Fin d)

include hJ in
private theorem pairEval_zero : overlapIdeal J i j ≤ RingHom.ker (pairEval J i j).toRingHom := by
  apply Ideal.span_le.mpr
  intro P hP
  change pairEval J i j P = 0
  rcases hP with hP | ⟨⟨l, k⟩, rfl⟩
  · obtain ⟨b, g, hg, rfl⟩ := mem_iUnion.mp hP
    cases b
    · rw [pairEval_false]
      exact hJ.overlap j i hg
    · rw [pairEval_true]
      rw [← localize_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (show g ∈ J j from hg), map_zero]
  · simp only [Overlap.minor, map_sub, map_mul, pairEval_X_false, pairEval_X_true,
      changePatch_X]
    ring

/-- Substitution into the two blocks gives a well-defined morphism on
the symmetric presentation of the intersection. -/
def toIntersection : OverlapRing J i j →ₐ[ℂ] Intersection J j i :=
  Ideal.Quotient.liftₐ _ (pairEval J i j) (fun _ hp => hJ.pairEval_zero i j hp)

private theorem toIntersection_proj (P : Overlap.Poly T d) :
    hJ.toIntersection i j (overlapProj J i j P) = pairEval J i j P := rfl

theorem toIntersection_first :
    (hJ.toIntersection i j).comp (restrict J i j false) = switchPatch hJ j i := by
  apply AlgHom.ext
  intro x
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective (I := J i) x
  exact pairEval_false J i j P

theorem toIntersection_second :
    (hJ.toIntersection i j).comp (restrict J i j true) = localize J j i := by
  apply AlgHom.ext
  intro x
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective (I := J j) x
  exact pairEval_true J i j P

/-- Give the second block the literal domain `Ring J j` so that the
scalar tower for localization is visible to instance search. -/
private def secondRestriction : Ring J j →ₐ[ℂ] OverlapRing J i j := restrict J i j true

/-- The restriction from the second patch already inverts the required
coordinate. Hence it induces a map from the localized ring. -/
def ofIntersection : Intersection J j i →ₐ[ℂ] OverlapRing J i j :=
  IsLocalization.Away.liftAlgHom (R := Ring J j) (S := Intersection J j i) (coord J j i)
    (f := secondRestriction (J := J) i j)
    (show IsUnit (secondRestriction (J := J) i j (coord J j i)) from hJ.isUnit_restrict i j)

theorem ofIntersection_localize (y : Ring J j) :
    hJ.ofIntersection i j (localize J j i y) = restrict J i j true y := by
  rw [ofIntersection, IsLocalization.Away.liftAlgHom_apply]
  exact IsLocalization.Away.lift_eq (R := Ring J j) (S := Intersection J j i) (coord J j i)
    (g := (secondRestriction (J := J) i j).toRingHom)
    (show IsUnit (secondRestriction (J := J) i j (coord J j i)) from hJ.isUnit_restrict i j) y

theorem ofIntersection_inclusion (P : MvPolynomial (Fin d) T) :
    hJ.ofIntersection i j (inclusion J j i P) = overlapProj J i j (Overlap.block true P) := by
  rw [← localize_mk, ofIntersection_localize]
  exact restrict_mk J i j true P

/-- The inverted coordinate is represented by entry `j` of the first
tuple, as follows from the minor on columns `i` and `j`. -/
theorem ofIntersection_inv :
    hJ.ofIntersection i j (IsLocalization.Away.invSelf
      (S := Intersection J j i) (coord J j i)) = overlapProj J i j (X (false, j)) := by
  apply (hJ.isUnit_restrict i j).mul_left_cancel
  have hi : restrict J i j true (coord J j i) = overlapProj J i j (X (true, i)) :=
    restrict_coord J i j true i
  conv_rhs => rw [hi, hJ.overlap_unit]
  rw [← hJ.ofIntersection_localize i j (coord J j i), ← map_mul,
    localize, IsScalarTower.toAlgHom_apply, IsLocalization.Away.mul_invSelf, map_one]

theorem toIntersection_comp_ofIntersection :
    (hJ.toIntersection i j).comp (hJ.ofIntersection i j) = AlgHom.id ℂ _ := by
  apply IsLocalization.algHom_ext (Submonoid.powers (coord J j i))
  apply AlgHom.ext
  intro x
  change hJ.toIntersection i j (hJ.ofIntersection i j (localize J j i x)) = localize J j i x
  rw [ofIntersection_localize]
  exact DFunLike.congr_fun (hJ.toIntersection_second i j) x

theorem ofIntersection_comp_toIntersection :
    (hJ.ofIntersection i j).comp (hJ.toIntersection i j) = AlgHom.id ℂ _ := by
  apply AlgHom.ext
  intro x
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (overlapIdeal J i j) x
  change hJ.ofIntersection i j (hJ.toIntersection i j (overlapProj J i j P)) = overlapProj J i j P
  rw [toIntersection_proj]
  induction P using MvPolynomial.induction_on with
  | C r => rw [pairEval_C, ofIntersection_inclusion, Overlap.block_C]
  | add _ _ hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X _ l hp =>
    rw [map_mul, map_mul, map_mul, hp]
    rcases l with ⟨_ | _, l⟩
    · rw [pairEval_X_false, changePatch_X, map_mul, ofIntersection_inv,
        ofIntersection_inclusion, Overlap.block_X, hJ.overlap_coord]
    · rw [pairEval_X_true, ofIntersection_inclusion, Overlap.block_X]

/-- The canonical algebra equivalence from the two-block presentation
to the standard localization of the `j`-th affine patch. -/
@[expose] def overlapEquiv : OverlapRing J i j ≃ₐ[ℂ] Intersection J j i :=
  AlgEquiv.ofAlgHom (hJ.toIntersection i j) (hJ.ofIntersection i j)
    (hJ.toIntersection_comp_ofIntersection i j) (hJ.ofIntersection_comp_toIntersection i j)

theorem overlapEquiv_first :
    (hJ.overlapEquiv i j).toAlgHom.comp (restrict J i j false) = switchPatch hJ j i :=
  hJ.toIntersection_first i j

theorem overlapEquiv_second :
    (hJ.overlapEquiv i j).toAlgHom.comp (restrict J i j true) = localize J j i :=
  hJ.toIntersection_second i j

/-- The base algebra has the same image in both presentations. -/
theorem overlapEquiv_C (r : T) :
    hJ.overlapEquiv i j (overlapProj J i j (C r)) = algebraMap T (Intersection J j i) r :=
  (pairEval_C J i j r).trans (inclusion_C J j i r)

/-- The `i`-normalized representative has coordinates `X l / X i`. -/
theorem overlapEquiv_X_false (l : Fin d) :
    hJ.overlapEquiv i j (overlapProj J i j (X (false, l))) =
      IsLocalization.Away.invSelf (S := Intersection J j i) (coord J j i) *
        inclusion J j i (X l) :=
  (pairEval_X_false J i j l).trans (changePatch_X J j i l)

/-- The `j`-normalized representative is unchanged by localization. -/
theorem overlapEquiv_X_true (l : Fin d) :
    hJ.overlapEquiv i j (overlapProj J i j (X (true, l))) = inclusion J j i (X l) :=
  pairEval_X_true J i j l

end Compatible
end UniformSkoda.Embedded
