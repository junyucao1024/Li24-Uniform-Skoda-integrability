module

public import UniformSkoda.Proj.Standard
import UniformSkoda.Embedded.Equations
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Sections on an embedded projective scheme

For a closed immersion into `Proj T[X₀,…,X_{d-1}]`, the preimages of the
standard opens form an affine cover. Their section rings are quotients
of the polynomial ring by the kernels of normalized evaluation.
-/

public section
noncomputable section

open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace UniformSkoda.ProjectiveScheme

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {T : Type u} [CommRing T] {d : ℕ} {Z : Scheme.{u}} (f : Z ⟶ Space T d)

/-- The open subscheme in normalized coordinates with `X i = 1`. -/
abbrev chart (i : Fin d) : Z.Opens := f ⁻¹ᵁ standard T i

theorem iSup_chart : ⨆ i, chart f i = ⊤ := by
  unfold chart
  rw [← Scheme.Hom.preimage_iSup, iSup_standard, Scheme.Hom.preimage_top]

theorem affine_chart [IsClosedImmersion f] (i : Fin d) : IsAffineOpen (chart f i) :=
  (affine_standard T i).preimage f

/-- Evaluate `P(Xₗ / Xᵢ)` on the corresponding open of `Z`. -/
@[expose] def evaluate (i : Fin d) :
    MvPolynomial (Fin d) T →+* Γ(Z, chart f i) :=
  (f.app (standard T i)).hom.comp (sectionMap T i)

theorem evaluate_surjective [IsClosedImmersion f] (i : Fin d) :
    Function.Surjective (evaluate f i) :=
  (f.app_surjective _ (affine_standard T i)).comp (sectionMap_surjective T i)

@[simp] theorem evaluate_self (i : Fin d) : evaluate f i (X i) = 1 := by
  rw [evaluate, RingHom.comp_apply, sectionMap_self, map_one]

/-- The defining ideal of each affine chart. -/
@[expose] def ideals : Embedded.Patches T d := fun i => RingHom.ker (evaluate f i)

theorem mem_ideals (i : Fin d) (P : MvPolynomial (Fin d) T) :
    P ∈ ideals f i ↔ evaluate f i P = 0 := Iff.rfl

/-- Comparison to sections of the structure sheaf on the *given* scheme. -/
@[expose] def quotientEquiv [IsClosedImmersion f] (i : Fin d) :
    Embedded.Ring (ideals f) i ≃+* Γ(Z, chart f i) :=
  RingHom.quotientKerEquivOfSurjective (evaluate_surjective f i)

@[simp] theorem quotientEquiv_mk [IsClosedImmersion f] (i : Fin d)
    (P : MvPolynomial (Fin d) T) :
    quotientEquiv f i (Ideal.Quotient.mk (ideals f i) P) = evaluate f i P := rfl

/-- The common domain of a pair of normalized coordinate systems. -/
abbrev common (j i : Fin d) : Z.Opens := f ⁻¹ᵁ Proj.basicOpen (grading T d) (X j * X i)

theorem common_eq (j i : Fin d) : common f j i = chart f j ⊓ chart f i := by
  rw [common, Proj.basicOpen_mul, Scheme.Hom.preimage_inf]

theorem common_basic (j i : Fin d) :
    common f j i = Z.basicOpen (evaluate f j (X i)) := by
  rw [common_eq, evaluate, RingHom.comp_apply]
  change f ⁻¹ᵁ standard T j ⊓ f ⁻¹ᵁ standard T i =
    Z.basicOpen (f.app _ (sectionMap T j (X i)))
  rw [← Scheme.Hom.preimage_basicOpen, basicOpen_ratio, Scheme.Hom.preimage_inf]

/-- Section map on the inverse image of any distinguished open. -/
@[expose] def fromAway (P : MvPolynomial (Fin d) T) :
    Away (grading T d) P →+* Γ(Z, f ⁻¹ᵁ Proj.basicOpen (grading T d) P) :=
  (f.app _).hom.comp (Proj.awayToSection (grading T d) P).hom

/-- The restriction of the evaluation of a normalized polynomial can
be computed first in the homogeneous localization. -/
theorem restrict_evaluate {i j : Fin d} {x : MvPolynomial (Fin d) T}
    (hx : x = X i * X j) (h : f ⁻¹ᵁ Proj.basicOpen (grading T d) x ≤ chart f i)
    (P : MvPolynomial (Fin d) T) :
    (Z.presheaf.map (homOfLE h).op).hom (evaluate f i P) =
      fromAway f x (awayMap (grading T d) (mem_one T j) hx (normalize T i P)) := by
  have he := Proj.awayMap_awayToSection (grading T d) (mem_one T j) hx
  have hm := congrArg (· ≫ f.app (Proj.basicOpen (grading T d) x)) he
  rw [Category.assoc, Category.assoc, f.naturality] at hm
  exact (ConcreteCategory.congr_hom hm (normalize T i P)).symm

theorem common_left (j i : Fin d) : common f j i ≤ chart f j :=
  (common_eq f j i).le.trans inf_le_left

theorem common_right (j i : Fin d) : common f j i ≤ chart f i :=
  (common_eq f j i).le.trans inf_le_right

/-- The normalized values of a homogeneous polynomial on `Z` transform
by a power of the transition function of the tautological coordinates. -/
theorem restrict_homogeneous (j i : Fin d) {n : ℕ} {P : MvPolynomial (Fin d) T}
    (hp : P.IsHomogeneous n) :
    (Z.presheaf.map (homOfLE (common_left f j i)).op).hom (evaluate f j (X i)) ^ n *
        (Z.presheaf.map (homOfLE (common_right f j i)).op).hom (evaluate f i P) =
      (Z.presheaf.map (homOfLE (common_left f j i)).op).hom (evaluate f j P) := by
  rw [restrict_evaluate f (j := i) rfl (common_left f j i),
    restrict_evaluate f (mul_comm (X j) (X i)) (common_right f j i),
    restrict_evaluate f (j := i) rfl (common_left f j i), normalize_X]
  simpa only [map_mul, map_pow, left, right] using
    congrArg (fromAway f (X j * X i)) (change_homogeneous T j i hp)

/-- A section on an affine open vanishes on a principal open if and only
if a power of the defining function annihilates the section. -/
theorem vanish_on_basic {U V : Z.Opens} (hU : IsAffineOpen U) (h : V ≤ U)
    (x y : Γ(Z, U)) (he : V = Z.basicOpen x) :
    (Z.presheaf.map (homOfLE h).op).hom y = 0 ↔ ∃ l : ℕ, x ^ l * y = 0 := by
  subst V
  let := hU.isLocalization_basicOpen x
  change algebraMap Γ(Z, U) Γ(Z, Z.basicOpen x) y = 0 ↔ _
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers x)]
  exact ⟨fun ⟨⟨_, l, rfl⟩, hl⟩ => ⟨l, hl⟩, fun ⟨l, hl⟩ => ⟨⟨_, l, rfl⟩, hl⟩⟩

variable [IsClosedImmersion f]

theorem clear_equation (j i : Fin d) {n : ℕ} {P : MvPolynomial (Fin d) T}
    (hp : P.IsHomogeneous n) (hi : P ∈ ideals f i) :
    ∃ l : ℕ, X i ^ l * P ∈ ideals f j := by
  have hz : evaluate f i P = 0 := hi
  have h := restrict_homogeneous f j i hp
  rw [hz, map_zero, mul_zero] at h
  obtain ⟨l, hl⟩ := (vanish_on_basic (affine_chart f j) (common_left f j i)
    (evaluate f j (X i)) (evaluate f j P) (common_basic f j i)).mp h.symm
  exact ⟨l, by rw [mem_ideals, map_mul, map_pow, hl]⟩

/-- The affine ideals of any closed immersion agree scheme-theoretically
on all intersections, including when the coordinate rings are nonreduced. -/
theorem compatible : Embedded.Compatible (ideals f) := by
  refine ⟨fun i => by rw [mem_ideals, map_sub, map_one, evaluate_self, sub_self], ?_⟩
  intro j i P hp
  have hx : Embedded.changePatch (ideals f) j i (X i) = 1 := by
    rw [Embedded.changePatch, eval₂Hom_X', Pi.smul_apply, smul_eq_mul, mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := Embedded.Intersection (ideals f) j i)
      (Embedded.coord (ideals f) j i)
  have hi : Embedded.homogenizeAt i P ∈ ideals f i := by
    rw [mem_ideals, Embedded.eval_homogenizeAt _ (evaluate_self f i)]
    exact hp
  change Embedded.changePatch (ideals f) j i P = 0
  have hh := Embedded.homogeneous_homogenizeAt i P
  rw [← Embedded.eval_homogenizeAt _ hx P, Embedded.changePatch_homogeneous _ _ _ hh,
    Embedded.inclusion_eq_zero_iff.mpr (clear_equation f j i hh hi), mul_zero]

end UniformSkoda.ProjectiveScheme
