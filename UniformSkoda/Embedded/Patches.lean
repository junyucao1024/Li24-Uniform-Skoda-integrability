module

public import UniformSkoda.Reduction.AffinePatch
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic

/-!
# Closed families in a projective embedding

Li §1 fixes an embedding by a power of the polarization. Here we allow
arbitrary ideals on the standard affine open sets of projective space.
The normalized cone presentation keeps the equation `X i = 1` in the
ideal of the `i`-th patch. Compatibility is tested by the ordinary
coordinate change on each overlap, in the localized quotient ring.
No choice of equations on the whole projective space is required.
-/

public section
noncomputable section

open Set MvPolynomial

namespace UniformSkoda.Embedded

variable {T : Type*} [CommRing T] {d k : ℕ}

/-- Defining ideals on the affine patches of projective space over `T`. -/
abbrev Patches (T : Type*) [CommRing T] (d : ℕ) :=
  Fin d → Ideal (MvPolynomial (Fin d) T)

/-- The coordinate ring of the normalized patch. -/
abbrev Ring (J : Patches T d) (i : Fin d) := MvPolynomial (Fin d) T ⧸ J i

/-- The affine coordinate `X i` on the patch with `X j = 1`. -/
@[expose] def coord (J : Patches T d) (j i : Fin d) : Ring J j :=
  Ideal.Quotient.mk (J j) (X i)

/-- Localize the `j`-th patch at the coordinate `X i`. -/
abbrev Intersection (J : Patches T d) (j i : Fin d) :=
  Localization.Away (coord J j i)

/-- Evaluation in the coordinates of patch `j` on its intersection with `i`. -/
@[expose] def inclusion (J : Patches T d) (j i : Fin d) :
    MvPolynomial (Fin d) T →+* Intersection J j i :=
  (algebraMap (Ring J j) _).comp (Ideal.Quotient.mk (J j))

/-- Evaluate equations on patch `i` by replacing `X l` with `X l / X i` in patch `j`. -/
@[expose] def changePatch (J : Patches T d) (j i : Fin d) :
    MvPolynomial (Fin d) T →+* Intersection J j i :=
  eval₂Hom ((inclusion J j i).comp C)
    (IsLocalization.Away.invSelf (S := Intersection J j i) (coord J j i) •
      fun l => inclusion J j i (X l))

/-- The ideals describe closed subspaces which agree scheme-theoretically
on all standard intersections. The second condition runs in both directions. -/
structure Compatible (J : Patches T d) : Prop where
  normalized : ∀ i, X i - 1 ∈ J i
  overlap : ∀ j i, J i ≤ RingHom.ker (changePatch J j i)

variable {J : Patches T d} {i j : Fin d} {P : MvPolynomial (Fin d) T} {n : ℕ}

/-- Homogeneity applies also when the scaling factor is a scalar
in the target algebra, such as an inverted coordinate. -/
theorem eval₂_smul {S : Type*} [CommRing S] (hp : P.IsHomogeneous n)
    (φ : T →+* S) (v : Fin d → S) (c : S) :
    eval₂Hom φ (c • v) P = c ^ n * eval₂Hom φ v P := by
  change eval₂ φ (c • v) P = c ^ n * eval₂ φ v P
  rw [← eval_map, ← eval_map, (hp.map φ).eval_smul]

theorem changePatch_homogeneous (J : Patches T d) (j i : Fin d) (hp : P.IsHomogeneous n) :
    changePatch J j i P =
      IsLocalization.Away.invSelf (S := Intersection J j i) (coord J j i) ^ n *
        inclusion J j i P := by
  have he : eval₂Hom ((inclusion J j i).comp C)
      (fun l => inclusion J j i (X l)) = inclusion J j i := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [eval₂Hom_C, RingHom.comp_apply]
    · intro l
      rw [eval₂Hom_X']
  rw [changePatch, eval₂_smul hp, he]

theorem inclusion_eq_zero_iff :
    inclusion J j i P = 0 ↔ ∃ l : ℕ, X i ^ l * P ∈ J j := by
  change algebraMap (Ring J j) (Intersection J j i) (Ideal.Quotient.mk (J j) P) = 0 ↔ _
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (coord J j i))]
  constructor
  · rintro ⟨⟨_, l, rfl⟩, h⟩
    refine ⟨l, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_mul, map_pow]
    exact h
  · rintro ⟨l, hl⟩
    refine ⟨⟨_, l, rfl⟩, ?_⟩
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hl
    rw [map_mul, map_pow] at h
    exact h

/-- An equation valid on the `i`-th patch can be multiplied by a power
of `X i` to give an equation on any other patch. -/
theorem Compatible.clear (h : Compatible J) (hp : P.IsHomogeneous n) (hi : P ∈ J i) (j : Fin d) :
    ∃ l : ℕ, X i ^ l * P ∈ J j := by
  apply inclusion_eq_zero_iff.mp
  have he : changePatch J j i P = 0 := h.overlap j i hi
  rw [changePatch_homogeneous J j i hp] at he
  have hg := congrArg ((algebraMap (Ring J j) (Intersection J j i) (coord J j i)) ^ n * ·) he
  rwa [← mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul, mul_zero] at hg

/-- Check that every system of global homogeneous equations gives the
standard overlap maps for closed projective families. -/
theorem compatible_patchIdeal (Q : Fin k → MvPolynomial (Fin d) T)
    (D : Fin k → ℕ) (h : ∀ l, (Q l).IsHomogeneous (D l)) :
    Compatible (Reduction.Projective.patchIdeal Q) := by
  let J := Reduction.Projective.patchIdeal Q
  refine ⟨fun _ => Ideal.subset_span (Or.inr rfl), ?_⟩
  intro j i
  apply Ideal.span_le.mpr
  rintro P (⟨l, rfl⟩ | hP)
  · change changePatch J j i (Q l) = 0
    rw [changePatch_homogeneous J j i (h l), inclusion_eq_zero_iff.mpr
      (show ∃ l' : ℕ, X i ^ l' * Q l ∈ J j from
        ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span (Or.inl ⟨l, rfl⟩)⟩), mul_zero]
  · obtain rfl : P = X i - 1 := hP
    change changePatch J j i (X i - 1) = 0
    rw [map_sub, map_one, sub_eq_zero, changePatch, eval₂Hom_X', Pi.smul_apply, smul_eq_mul, mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := Intersection J j i) (coord J j i)

end UniformSkoda.Embedded
