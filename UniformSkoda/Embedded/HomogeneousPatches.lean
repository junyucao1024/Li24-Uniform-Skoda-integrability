module

public import UniformSkoda.Embedded.Section
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Homogeneous ideals and the affine patches in Li §1

Fix the projective embedding by a power of the polarization. A homogeneous
ideal of the cone gives compatible affine ideals over an arbitrary base
ring. Over a complex point of the base, the fibre is the common zero set
of all elements of the original ideal, including sums of different degrees.
The compatibility proof and the calculation of the fibre both use the
homogeneous components inside the ideal.
-/

public section
noncomputable section

open Set MvPolynomial
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Embedded.Homogeneous

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A homogeneous ideal for the ordinary total degree grading on the
homogeneous coordinates of the fixed embedding. -/
abbrev ConeIdeal (T : Type*) [CommRing T] (d : ℕ) :=
  HomogeneousIdeal (homogeneousSubmodule (Fin d) T)

variable {T : Type*} [CommRing T] {d : ℕ} (I : ConeIdeal T d)

/-- The ideal on the affine open with coordinate `i` normalized to one. -/
@[expose] def patches : Patches T d := fun i => I.toIdeal ⊔ Ideal.span {X i - 1}

/-- Containment in an arbitrary ideal can be checked one homogeneous
degree at a time. The target need not be homogeneous. -/
theorem le_iff_homogeneous (K : Ideal (MvPolynomial (Fin d) T)) :
    I.toIdeal ≤ K ↔ ∀ (n : ℕ) (P : MvPolynomial (Fin d) T),
      P.IsHomogeneous n → P ∈ I.toIdeal → P ∈ K := by
  refine ⟨fun h _ _ _ hp => h hp, ?_⟩
  intro h P hp
  rw [← sum_homogeneousComponent P]
  exact K.sum_mem fun n _ => h n _ (homogeneousComponent_isHomogeneous n P)
    (homogeneousComponent_mem_of_mem I.isHomogeneous hp n)

theorem le_patch (i : Fin d) : I.toIdeal ≤ patches I i := le_sup_left

theorem normalized (i : Fin d) : X i - 1 ∈ patches I i :=
  (show Ideal.span {X i - 1} ≤ patches I i from le_sup_right) (Ideal.subset_span rfl)

/-- A normalized equation holds wherever the cone ideal vanishes
and the distinguished coordinate can be inverted. -/
theorem patch_le_ker {J : Patches T d} {j : Fin d} (hJ : I.toIdeal ≤ J j) (i : Fin d) :
    patches I i ≤ RingHom.ker (changePatch J j i) := by
  refine sup_le ((le_iff_homogeneous I _).mpr ?_) (Ideal.span_le.mpr (singleton_subset_iff.mpr ?_))
  · intro n P hn hp
    change changePatch J j i P = 0
    rw [changePatch_homogeneous _ _ _ hn, inclusion_eq_zero_iff.mpr
      (show ∃ l : ℕ, X i ^ l * P ∈ J j from
        ⟨0, by rw [pow_zero, one_mul]; exact hJ hp⟩), mul_zero]
  · change changePatch J j i (X i - 1) = 0
    rw [map_sub, map_one, sub_eq_zero, changePatch, eval₂Hom_X', Pi.smul_apply, smul_eq_mul, mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := Intersection J j i) (coord J j i)

/-- The normalized affine equations agree in the localized rings of
every pair of patches, before passing to complex points. -/
theorem compatible : Compatible (patches I) :=
  ⟨normalized I, fun j => patch_le_ker I (le_patch I j)⟩

/-- Homogeneous generators, with any index type, determine these ideals. -/
theorem patches_of_span {ι : Type*} (Q : ι → MvPolynomial (Fin d) T)
    (hQ : I.toIdeal = Ideal.span (range Q)) (i : Fin d) :
    patches I i = Ideal.span (range Q ∪ {X i - 1}) := by
  rw [patches, hQ, Ideal.span_union]

/-- A finite homogeneous generating set for the actual ideal of the cone.
No saturation or passage to radicals enters this choice. -/
theorem exists_generators [IsNoetherianRing T] :
    ∃ (k : ℕ) (Q : Fin k → MvPolynomial (Fin d) T) (D : Fin k → ℕ),
      (∀ j, (Q j).IsHomogeneous (D j)) ∧ I.toIdeal = Ideal.span (range Q) := by
  classical
  let S := {P : MvPolynomial (Fin d) T | (∃ n, P.IsHomogeneous n) ∧ P ∈ I.toIdeal}
  have he : I.toIdeal = Ideal.span S :=
    le_antisymm ((le_iff_homogeneous I _).mpr fun n _ hn hp =>
      Ideal.subset_span ⟨⟨n, hn⟩, hp⟩) (Ideal.span_le.mpr fun _ hp => hp.2)
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial (Fin d) T) S).mp (IsNoetherian.noetherian _)
  let e := (Fintype.equivFin s).symm
  let Q : Fin (Fintype.card s) → MvPolynomial (Fin d) T := Subtype.val ∘ e
  have hQ : range Q = (s : Set (MvPolynomial (Fin d) T)) := by
    unfold Q
    rw [range_comp, e.range_eq_univ, image_univ]
    exact Subtype.range_coe
  choose D hD using fun j => (hs (show Q j ∈ s from (e j).property)).1
  exact ⟨_, Q, D, hD, by rw [hQ, he]; exact hspan⟩

variable [Algebra ℂ T] (q : ComplexPoint T)

/-- Projective common zeros of the given ideal over the base point `q`. -/
@[expose] def commonZeros : Set (Point d) :=
  {x | ∀ P ∈ I.toIdeal, q.polynomialPoint x.rep P = 0}

/-- Scaling a vector preserves vanishing of the entire ideal. Each
homogeneous component is scaled separately. -/
theorem vanish_smul (v : Vec d) (c : ℂ)
    (h : ∀ P ∈ I.toIdeal, q.polynomialPoint v P = 0) :
    ∀ P ∈ I.toIdeal, q.polynomialPoint (c • v) P = 0 := by
  change I.toIdeal ≤ RingHom.ker (q.polynomialPoint (c • v)).toRingHom
  refine (le_iff_homogeneous I _).mpr ?_
  intro n P hn hp
  change q.polynomialPoint (c • v) P = 0
  rw [polynomialPoint_smul q _ _ hn, h _ hp, mul_zero]

theorem vanish_smul_iff (v : Vec d) {c : ℂ} (hc : c ≠ 0) :
    (∀ P ∈ I.toIdeal, q.polynomialPoint (c • v) P = 0) ↔
      ∀ P ∈ I.toIdeal, q.polynomialPoint v P = 0 := by
  refine ⟨fun h => ?_, vanish_smul I q v c⟩
  simpa only [inv_smul_smul₀ hc] using vanish_smul I q _ c⁻¹ h

/-- The common zero condition can be tested on any representative. -/
theorem mk_mem_commonZeros_iff (v : Vec d) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ commonZeros I q ↔
      ∀ P ∈ I.toIdeal, q.polynomialPoint v P = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change (∀ P ∈ I.toIdeal, q.polynomialPoint (Projectivization.mk ℂ v hv).rep P = 0) ↔ _
  rw [← ha, Units.smul_def, vanish_smul_iff I q v a.ne_zero]

/-- Closedness over every complex point of the base. This uses the quotient
topology on projective space and requires no continuity of the chosen
representative. -/
theorem isClosed_commonZeros : IsClosed (commonZeros I q) := by
  rw [← (Projectivization.isQuotientMap_mk' (K := ℂ) (V := Vec d)).isClosed_preimage]
  have he : Projectivization.mk' ℂ ⁻¹' commonZeros I q =
      ⋂ P ∈ I.toIdeal, {v : {v : Vec d // v ≠ 0} |
        (eval v.val) (MvPolynomial.map q.toRingHom P) = 0} := by
    ext v
    simp only [mem_preimage, mem_iInter, mem_ofPred_eq, eval_map]
    rw [show Projectivization.mk' ℂ v = Projectivization.mk ℂ v.val v.property from rfl,
      mk_mem_commonZeros_iff]
    simp only [ComplexPoint.polynomialPoint_eval]
  rw [he]
  exact isClosed_iInter fun P => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_eval (MvPolynomial.map q.toRingHom P)).comp continuous_subtypeVal)
      continuous_const

theorem isCompact_commonZeros : IsCompact (commonZeros I q) :=
  (isClosed_commonZeros I q).isCompact

theorem mem_commonZeros_iff_homogeneous (x : Point d) :
    x ∈ commonZeros I q ↔ ∀ (n : ℕ) (P : MvPolynomial (Fin d) T),
      P.IsHomogeneous n → P ∈ I.toIdeal → q.polynomialPoint x.rep P = 0 :=
  le_iff_homogeneous I (RingHom.ker (q.polynomialPoint x.rep).toRingHom)

/-- Vanishing on any family of generators of the cone ideal suffices. -/
theorem mem_commonZeros_iff_of_span {ι : Type*} (Q : ι → MvPolynomial (Fin d) T)
    (hQ : I.toIdeal = Ideal.span (range Q)) (x : Point d) :
    x ∈ commonZeros I q ↔ ∀ j, q.polynomialPoint x.rep (Q j) = 0 := by
  change I.toIdeal ≤ RingHom.ker (q.polynomialPoint x.rep).toRingHom ↔ _
  rw [hQ, Ideal.span_le, range_subset_iff]
  rfl

/-- One normalized representative suffices on any patch containing the point. -/
theorem mem_commonZeros_iff_patch {x : Point d} {i : Fin d} (hi : x ∈ patch i) :
    x ∈ commonZeros I q ↔ ∀ P ∈ patches I i, q.polynomialPoint (lift i x) P = 0 := by
  have he : x ∈ commonZeros I q ↔
      ∀ P ∈ I.toIdeal, q.polynomialPoint (lift i x) P = 0 :=
    (vanish_smul_iff I q x.rep (inv_ne_zero hi)).symm
  rw [he]
  change I.toIdeal ≤ RingHom.ker (q.polynomialPoint (lift i x)).toRingHom ↔
    patches I i ≤ RingHom.ker (q.polynomialPoint (lift i x)).toRingHom
  refine ⟨fun h => sup_le h (Ideal.span_le.mpr (singleton_subset_iff.mpr ?_)),
    fun h => (le_patch I i).trans h⟩
  change q.polynomialPoint (lift i x) (X i - 1) = 0
  rw [map_sub, ComplexPoint.polynomialPoint_X, lift_self hi, map_one, sub_self]

/-- Equality as subsets of the original projective space, with its
embedding and Fubini–Study data unchanged. -/
theorem fibre_patches : fibre (patches I) = commonZeros I := by
  funext q
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := Projective.cover x
    exact (mem_commonZeros_iff_patch I q hi).mpr (hx i hi)
  · exact fun hx _ hi => (mem_commonZeros_iff_patch I q hi).mp hx

end UniformSkoda.Embedded.Homogeneous
