module

public import UniformSkoda.Proj.Values
public import UniformSkoda.Proj.AffinePoint

/-!
# A projective point as a morphism from the spectrum of the ground field

The description by normalized coordinates in any affine chart yields
the same `Spec ℂ`-valued point. Its composition with the structural
projection remembers the given base point.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

variable {T : Type} [CommRing T] [Algebra ℂ T] {d : ℕ} {P : Point d} {i j : Fin d}
  (q : ComplexPoint T)

/-- The spectrum of the complex ground field. -/
abbrev ground := Spec (CommRingCat.of ℂ)

/-- A complex base point viewed as a morphism. -/
@[expose] def basePoint : ground ⟶ Spec (.of T) := Spec.map (CommRingCat.ofHom q.toRingHom)

/-- A projective point computed in one affine chart. -/
@[expose] def pointAt (hi : P ∈ patch i) : ground ⟶ Space T d :=
  Spec.map (CommRingCat.ofHom (atChart q hi)) ≫
    Proj.awayι (grading T d) (X i) (mem_one T i) one_pos

private theorem pointAt_common (hi : P ∈ patch i)
    {x : MvPolynomial (Fin d) T} (hx : q.polynomialPoint P.rep x ≠ 0)
    (he : x = X i * X j) :
    pointAt q hi =
      Spec.map (CommRingCat.ofHom (atAway q P hx)) ≫
        Proj.awayι (grading T d) x
          (he ▸ SetLike.mul_mem_graded (mem_one T i) (mem_one T j)) (by decide) := by
  have h : q.polynomialPoint P.rep (X i) ≠ 0 := by
    rw [ComplexPoint.polynomialPoint_X]
    exact hi
  rw [pointAt, atChart, ← atAway_restrict q P h hx (mem_one T i) (mem_one T j) he,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]

theorem pointAt_eq (hi : P ∈ patch i) (hj : P ∈ patch j) :
    pointAt q hi = pointAt q hj := by
  have h : q.polynomialPoint P.rep (X i * X j) ≠ 0 := by
    rw [map_mul, ComplexPoint.polynomialPoint_X, ComplexPoint.polynomialPoint_X]
    exact mul_ne_zero hi hj
  rw [pointAt_common q hi h (j := j) rfl, pointAt_common q hj h (mul_comm (X i) (X j))]

/-- The morphism defined by a projective point above `q`. -/
@[expose] def point (P : Point d) : ground ⟶ Space T d :=
  pointAt q (Projective.cover P).choose_spec

theorem point_eq (hi : P ∈ patch i) : point q P = pointAt q hi :=
  pointAt_eq q _ hi

/-- Evaluation on the structure sheaf of a standard open. -/
@[expose] def atSection (hi : P ∈ patch i) : Γ(Space T d, standard T i) ⟶ .of ℂ :=
  (Proj.basicOpenIsoAway (grading T d) (X i) (mem_one T i) one_pos).inv ≫
    CommRingCat.ofHom (atChart q hi)

theorem away_atSection (hi : P ∈ patch i) :
    Proj.awayToSection (grading T d) (X i) ≫ atSection q hi =
      CommRingCat.ofHom (atChart q hi) := by
  rw [atSection, ← Proj.basicOpenIsoAway_hom _ _ (mem_one T i) one_pos, Iso.hom_inv_id_assoc]

theorem atSection_eval (hi : P ∈ patch i) (g : MvPolynomial (Fin d) T) :
    (atSection q hi).hom (sectionMap T i g) = q.polynomialPoint (lift i P) g := by
  have h := ConcreteCategory.congr_hom (away_atSection q hi) (normalize T i g)
  exact h.trans (atChart_apply q hi g)

theorem standard_fromSpec (T : Type) [CommRing T] (i : Fin d) :
    (affine_standard T i).fromSpec =
      Spec.map (Proj.awayToSection (grading T d) (X i)) ≫
        Proj.awayι (grading T d) (X i) (mem_one T i) one_pos := by
  have : IsIso (standard T i).toSpecΓ := by
    rw [← (affine_standard T i).isoSpec_hom]
    infer_instance
  rw [← cancel_epi (standard T i).toSpecΓ, IsAffineOpen.toSpecΓ_fromSpec, ← Category.assoc]
  let e := Proj.basicOpenIsoSpec (grading T d) (X i) (mem_one T i) one_pos
  change _ = e.hom ≫ e.inv ≫ _
  rw [Iso.hom_inv_id_assoc]

theorem point_fromSpec (hi : P ∈ patch i) :
    point q P = Spec.map (atSection q hi) ≫ (affine_standard T i).fromSpec := by
  rw [standard_fromSpec, ← Category.assoc, ← Spec.map_comp, away_atSection, point_eq q hi]
  rfl

theorem point_projection (P : Point d) : point q P ≫ projection T d = basePoint q := by
  obtain ⟨i, hi⟩ := Projective.cover P
  rw [point_eq q hi, pointAt, projection, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, basePoint]
  congr 1
  ext a
  have h := atChart_apply q hi (C a)
  rw [normalize_C, ComplexPoint.polynomialPoint_C] at h
  exact h

end UniformSkoda.ProjectiveScheme
