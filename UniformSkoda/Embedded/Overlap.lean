module

public import UniformSkoda.Embedded.Section

/-!
# Pairwise projective overlaps and the usual affine restriction maps

Take the two normalized representatives of a point, on the patches with
coordinates `i` and `j` respectively set to one. The rank-one minors
identify the first representative with the second divided by the
`i`-th entry of the second. The same rules hold as identities in the
coordinate rings, including intersections with nilpotents or empty
intersections.
-/

public section
noncomputable section

open Set MvPolynomial
open UniformSkoda.Reduction.Projective

namespace UniformSkoda.Embedded

variable {T : Type*} [CommRing T] [Algebra ℂ T] {d : ℕ}

/-- The symmetric two-block presentation of the ring of the intersection. -/
abbrev OverlapRing (J : Patches T d) (i j : Fin d) :=
  Overlap.Poly T d ⧸ overlapIdeal J i j

variable (J : Patches T d) (i j : Fin d)

/-- Projection from polynomials in the two normalized representatives. -/
@[expose] def overlapProj : Overlap.Poly T d →ₐ[ℂ] OverlapRing J i j :=
  Ideal.Quotient.mkₐ ℂ _

theorem restrict_mk (b : Bool) (P : MvPolynomial (Fin d) T) :
    restrict J i j b (Ideal.Quotient.mk (J (Overlap.idx i j b)) P) =
      overlapProj J i j (Overlap.block b P) := rfl

theorem restrict_coord (b : Bool) (l : Fin d) :
    restrict J i j b (coord J (Overlap.idx i j b) l) =
      overlapProj J i j (X (b, l)) := by
  rw [coord, restrict_mk, Overlap.block_X]

/-- The minors hold in the quotient regardless of the chosen coefficients
of the original family. -/
theorem overlap_minor (l k : Fin d) :
    overlapProj J i j (X (false, l)) * overlapProj J i j (X (true, k)) =
      overlapProj J i j (X (false, k)) * overlapProj J i j (X (true, l)) := by
  have h : overlapProj J i j (Overlap.minor (l, k)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (mem_range_self _)))
  simpa only [Overlap.minor, map_sub, map_mul, sub_eq_zero] using h

/-- The second representative lives on patch `j`. The usual restriction
there is localization at the coordinate `i`. -/
@[expose] def localize (j i : Fin d) : Ring J j →ₐ[ℂ] Intersection J j i :=
  IsScalarTower.toAlgHom ℂ (Ring J j) (Intersection J j i)

theorem localize_mk (j i : Fin d) (P : MvPolynomial (Fin d) T) :
    localize J j i (Ideal.Quotient.mk (J j) P) = inclusion J j i P := rfl

omit [Algebra ℂ T] in
/-- In the localization, the two representatives have the same values
on base functions. -/
theorem inclusion_C (j i : Fin d) (r : T) :
    inclusion J j i (C r) = algebraMap T (Intersection J j i) r := by
  rw [IsScalarTower.algebraMap_apply T (Ring J j)]
  rfl

omit [Algebra ℂ T] in
theorem changePatch_C (j i : Fin d) (r : T) :
    changePatch J j i (C r) = inclusion J j i (C r) := by
  rw [changePatch, eval₂Hom_C, RingHom.comp_apply]

omit [Algebra ℂ T] in
theorem changePatch_X (j i : Fin d) (l : Fin d) :
    changePatch J j i (X l) =
      IsLocalization.Away.invSelf (S := Intersection J j i) (coord J j i) *
        inclusion J j i (X l) := by
  rw [changePatch, eval₂Hom_X', Pi.smul_apply, smul_eq_mul]

variable {J} (hJ : Compatible J)

/-- The usual map on the first patch, with coordinates `X l / X i` in
the second patch. The overlap condition on the ideals gives descent. -/
@[expose] def switchPatch (hJ : Compatible J) (j i : Fin d) : Ring J i →ₐ[ℂ] Intersection J j i :=
  Ideal.Quotient.liftₐ _ (AlgHom.mk' (changePatch J j i) fun c P => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_apply,
      changePatch_C, inclusion_C, ← IsScalarTower.algebraMap_apply]) (fun _ hp => hJ.overlap j i hp)

theorem switchPatch_mk (hJ : Compatible J) (j i : Fin d) (P : MvPolynomial (Fin d) T) :
    switchPatch hJ j i (Ideal.Quotient.mk (J i) P) = changePatch J j i P := rfl

theorem switchPatch_coord (hJ : Compatible J) (j i : Fin d) (l : Fin d) :
    switchPatch hJ j i (coord J i l) =
      IsLocalization.Away.invSelf (S := Intersection J j i) (coord J j i) *
        localize J j i (coord J j l) :=
  changePatch_X J j i l

include hJ

omit [Algebra ℂ T] in
theorem Compatible.coord_self : coord J i i = 1 := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hJ.normalized i)
  rw [map_sub, map_one, sub_eq_zero] at h
  exact h

theorem Compatible.overlap_normalized (b : Bool) :
    overlapProj J i j (X (b, Overlap.idx i j b)) = 1 := by
  rw [← restrict_coord, hJ.coord_self, map_one]

/-- On the intersection the cross-coordinates are inverse. -/
theorem Compatible.overlap_unit :
    overlapProj J i j (X (true, i)) * overlapProj J i j (X (false, j)) = 1 := by
  rw [mul_comm, overlap_minor J i j j i,
    show overlapProj J i j (X (false, i)) = 1 from hJ.overlap_normalized i j false,
    show overlapProj J i j (X (true, j)) = 1 from hJ.overlap_normalized i j true, one_mul]

theorem Compatible.isUnit_restrict : IsUnit (restrict J i j true (coord J j i)) := by
  have he : restrict J i j true (coord J j i) = overlapProj J i j (X (true, i)) :=
    restrict_coord J i j true i
  rw [he]
  exact ⟨⟨_, _, hJ.overlap_unit i j, (mul_comm _ _).trans (hJ.overlap_unit i j)⟩, rfl⟩

/-- Every entry of the first tuple equals its `j`-th entry times the
corresponding entry of the second tuple. -/
theorem Compatible.overlap_coord (l : Fin d) :
    overlapProj J i j (X (false, j)) * overlapProj J i j (X (true, l)) =
      overlapProj J i j (X (false, l)) := by
  rw [overlap_minor, show overlapProj J i j (X (true, j)) = 1
    from hJ.overlap_normalized i j true, mul_one]

end UniformSkoda.Embedded
