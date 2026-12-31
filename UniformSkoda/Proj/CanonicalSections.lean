module

public import UniformSkoda.Proj.Closed
public import UniformSkoda.Embedded.Localization

/-!
# Complex section rings of a projective embedding

For a scheme mapping to projective space over a complex algebra, equip
the sections on each standard chart with their complex algebra structure.
The actual structure sheaf restrictions agree on constants. For a closed
immersion they are identified with the two maps into the localization
of the affine coordinate ring.
-/

public section
noncomputable section

open MvPolynomial AlgebraicGeometry CategoryTheory

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {T : Type u} [CommRing T] {d : ℕ} {Z : Scheme.{u}} (f : Z ⟶ Space T d)

/-- The two restrictions agree on the coefficient ring, by the
degree-zero case of the homogeneous transition identity. -/
theorem restrict_constants (j i : Fin d) (t : T) :
    (Z.presheaf.map (homOfLE (common_right f j i)).op).hom (evaluate f i (C t)) =
      (Z.presheaf.map (homOfLE (common_left f j i)).op).hom (evaluate f j (C t)) := by
  simpa only [pow_zero, one_mul] using restrict_homogeneous f j i (isHomogeneous_C _ t)

/-- Sections on the intersection as an algebra over the left chart,
using restriction in the structure sheaf. -/
@[expose, instance_reducible] def commonLeftAlgebra (j i : Fin d) :
    Algebra Γ(Z, chart f j) Γ(Z, common f j i) :=
  (Z.presheaf.map (homOfLE (common_left f j i)).op).hom.toAlgebra

attribute [local instance] commonLeftAlgebra

/-- Sections on the intersection are obtained by inverting the
coordinate ratio on the affine chart. -/
theorem common_isLocalization [IsClosedImmersion f] (j i : Fin d) :
    IsLocalization.Away (evaluate f j (X i)) Γ(Z, common f j i) :=
  (affine_chart f j).isLocalization_of_eq_basicOpen (evaluate f j (X i))
    (homOfLE (common_left f j i)) (common_basic f j i)

variable [Algebra ℂ T]

/-- The complex scalar action induced by evaluating constant polynomials. -/
@[expose, instance_reducible] def chartAlgebra (i : Fin d) : Algebra ℂ Γ(Z, chart f i) :=
  ((evaluate f i).comp (algebraMap ℂ (MvPolynomial (Fin d) T))).toAlgebra

attribute [local instance] chartAlgebra

/-- Restrict scalars from the left chart. The right chart gives the
same action by the degree-zero transition formula. -/
@[expose, instance_reducible] def commonAlgebra (j i : Fin d) : Algebra ℂ Γ(Z, common f j i) :=
  ((Z.presheaf.map (homOfLE (common_left f j i)).op).hom.comp
    (algebraMap ℂ Γ(Z, chart f j))).toAlgebra

attribute [local instance] commonAlgebra

theorem commonTower (j i : Fin d) :
    IsScalarTower ℂ Γ(Z, chart f j) Γ(Z, common f j i) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] commonTower

/-- The restriction from the left chart, as a complex algebra map. -/
@[expose] def restrictLeft (j i : Fin d) :
    Γ(Z, chart f j) →ₐ[ℂ] Γ(Z, common f j i) where
  __ := (Z.presheaf.map (homOfLE (common_left f j i)).op).hom
  commutes' _ := rfl

/-- The restriction from the right chart, as a complex algebra map. -/
@[expose] def restrictRight (j i : Fin d) :
    Γ(Z, chart f i) →ₐ[ℂ] Γ(Z, common f j i) where
  __ := (Z.presheaf.map (homOfLE (common_right f j i)).op).hom
  commutes' c := restrict_constants f j i (algebraMap ℂ T c)

theorem restrictLeft_apply (j i : Fin d) (x : Γ(Z, chart f j)) :
    restrictLeft f j i x = (Z.presheaf.map (homOfLE (common_left f j i)).op).hom x := rfl

theorem restrictRight_apply (j i : Fin d) (x : Γ(Z, chart f i)) :
    restrictRight f j i x = (Z.presheaf.map (homOfLE (common_right f j i)).op).hom x := rfl

variable [IsClosedImmersion f]

/-- The coordinate ring isomorphism with sections is complex linear. -/
@[expose] def chartEquiv (i : Fin d) :
    Embedded.Ring (ideals f) i ≃ₐ[ℂ] Γ(Z, chart f i) :=
  AlgEquiv.ofCommutes (quotientEquiv f i) fun _ => rfl

theorem chartEquiv_apply (i : Fin d) (x : Embedded.Ring (ideals f) i) :
    chartEquiv f i x = quotientEquiv f i x := rfl

@[simp] theorem chartEquiv_mk (i : Fin d) (P : MvPolynomial (Fin d) T) :
    chartEquiv f i (Ideal.Quotient.mk (ideals f i) P) = evaluate f i P := rfl

theorem chartEquiv_powers (j i : Fin d) :
    Submonoid.map (chartEquiv f j) (Submonoid.powers (Embedded.coord (ideals f) j i)) =
      Submonoid.powers (evaluate f j (X i)) :=
  Submonoid.map_powers _ _

attribute [local instance] common_isLocalization

/-- The localized quotient identifies canonically with the section ring
of the original intersection in the scheme. -/
@[expose] def commonEquiv (j i : Fin d) :
    Embedded.Intersection (ideals f) j i ≃ₐ[ℂ] Γ(Z, common f j i) :=
  IsLocalization.algEquivOfAlgEquiv _ _ (chartEquiv f j) (chartEquiv_powers f j i)

theorem commonEquiv_localize (j i : Fin d) (x : Embedded.Ring (ideals f) j) :
    commonEquiv f j i (Embedded.localize (ideals f) j i x) =
      restrictLeft f j i (chartEquiv f j x) :=
  IsLocalization.algEquivOfAlgEquiv_eq (S := Embedded.Intersection (ideals f) j i)
    (Q := Γ(Z, common f j i)) (chartEquiv_powers f j i) x

theorem commonEquiv_inclusion (j i : Fin d) (P : MvPolynomial (Fin d) T) :
    commonEquiv f j i (Embedded.inclusion (ideals f) j i P) =
      restrictLeft f j i (evaluate f j P) :=
  commonEquiv_localize f j i (Ideal.Quotient.mk (ideals f j) P)

/-- A homogeneous polynomial acquires the inverse power of the
transition coordinate when passing from the right chart to the left. -/
theorem commonEquiv_homogeneous (j i : Fin d) {n : ℕ} {P : MvPolynomial (Fin d) T}
    (hp : P.IsHomogeneous n) :
    commonEquiv f j i (Embedded.changePatch (ideals f) j i P) =
      restrictRight f j i (evaluate f i P) := by
  have hu : IsUnit (Embedded.inclusion (ideals f) j i (X i)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Embedded.Intersection (ideals f) j i)
      (Embedded.coord (ideals f) j i)
  have hinv : Embedded.inclusion (ideals f) j i (X i) *
      IsLocalization.Away.invSelf (S := Embedded.Intersection (ideals f) j i)
        (Embedded.coord (ideals f) j i) = 1 :=
    IsLocalization.Away.mul_invSelf (Embedded.coord (ideals f) j i)
  apply ((hu.map (commonEquiv f j i)).pow n).mul_left_cancel
  rw [← map_pow, ← map_mul, Embedded.changePatch_homogeneous _ _ _ hp, ← mul_assoc,
    ← mul_pow, hinv, one_pow, one_mul, commonEquiv_inclusion, map_pow, commonEquiv_inclusion]
  exact (restrict_homogeneous f j i hp).symm

/-- The same comparison for arbitrary polynomials by homogenizing
at the coordinate which equals one on the right chart. -/
theorem commonEquiv_changePatch (j i : Fin d) (P : MvPolynomial (Fin d) T) :
    commonEquiv f j i (Embedded.changePatch (ideals f) j i P) =
      restrictRight f j i (evaluate f i P) := by
  have hi : Embedded.changePatch (ideals f) j i (X i) = 1 := by
    rw [Embedded.changePatch_X, mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := Embedded.Intersection (ideals f) j i)
      (Embedded.coord (ideals f) j i)
  have h := commonEquiv_homogeneous f j i (Embedded.homogeneous_homogenizeAt i P)
  rwa [Embedded.eval_homogenizeAt _ hi, Embedded.eval_homogenizeAt _ (evaluate_self f i)] at h

/-- Compatibility of localization with the actual left restriction. -/
theorem commonEquiv_comp_localize (j i : Fin d) :
    (commonEquiv f j i).toAlgHom.comp (Embedded.localize (ideals f) j i) =
      (restrictLeft f j i).comp (chartEquiv f j).toAlgHom :=
  AlgHom.ext (commonEquiv_localize f j i)

/-- Compatibility of the normalized coordinate change with the actual
right restriction. -/
theorem commonEquiv_comp_switchPatch (j i : Fin d) :
    (commonEquiv f j i).toAlgHom.comp (Embedded.switchPatch (compatible f) j i) =
      (restrictRight f j i).comp (chartEquiv f i).toAlgHom := by
  apply AlgHom.ext
  intro x
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective (I := ideals f i) x
  exact commonEquiv_changePatch f j i P

end UniformSkoda.ProjectiveScheme
