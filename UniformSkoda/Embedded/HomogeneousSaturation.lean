module

public import UniformSkoda.Embedded.HomogeneousPatches
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Saturation and change of the ideal of a projective embedding

For the projective embedding in Li §1 the normalized affine coordinate
rings determine a unique saturated ideal. We identify saturation with
the usual condition involving a power of the irrelevant ideal, over
an arbitrary base ring. Consequently the normalization of the volume
in (2) can be carried out on the same affine rings.
-/

public section
noncomputable section

open Set MvPolynomial
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Embedded.Homogeneous

attribute [local instance] MvPolynomial.gradedAlgebra

variable {T : Type*} [CommRing T] {d : ℕ} (J : Patches T d) (I : ConeIdeal T d)

/-- The largest homogeneous ideal of equations valid in all affine rings. -/
@[expose] def globalIdeal : ConeIdeal T d :=
  Ideal.homogeneousCore (homogeneousSubmodule (Fin d) T) (⨅ i, J i)

theorem globalIdeal_le (i : Fin d) : (globalIdeal J).toIdeal ≤ J i :=
  (Ideal.toIdeal_homogeneousCore_le _ _).trans (iInf_le _ i)

theorem mem_globalIdeal_iff {P : MvPolynomial (Fin d) T} {n : ℕ} (hn : P.IsHomogeneous n) :
    P ∈ (globalIdeal J).toIdeal ↔ ∀ i, P ∈ J i := by
  refine ⟨fun hp i => globalIdeal_le J i hp, ?_⟩
  intro hp
  exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem
    (𝒜 := homogeneousSubmodule (Fin d) T) ⟨n, hn⟩ (Ideal.mem_iInf.mpr hp)

theorem globalIdeal_eq_span : (globalIdeal J).toIdeal = Ideal.span (equations J) := by
  refine le_antisymm ((le_iff_homogeneous _ _).mpr ?_) (Ideal.span_le.mpr ?_)
  · intro n P hn hp
    exact Ideal.subset_span ⟨⟨n, hn⟩, (mem_globalIdeal_iff J hn).mp hp⟩
  · rintro P ⟨⟨n, hn⟩, hp⟩
    exact (mem_globalIdeal_iff J hn).mpr hp

/-- Every compatible family of ideals is recovered on the nose. -/
theorem patches_globalIdeal (hJ : Compatible J) : patches (globalIdeal J) = J := by
  funext i
  rw [patches, globalIdeal_eq_span, hJ.span_eq]

/-- Saturation with respect to the irrelevant ideal. The equivalence
with the ideal-power definition is `mem_saturation_iff_irrelevant`. -/
@[expose] def saturation : ConeIdeal T d := globalIdeal (patches I)

theorem le_saturation : I.toIdeal ≤ (saturation I).toIdeal :=
  (le_iff_homogeneous I _).mpr fun _ _ hn hp =>
    (mem_globalIdeal_iff (patches I) hn).mpr fun i => le_patch I i hp

theorem patches_saturation : patches (saturation I) = patches I :=
  patches_globalIdeal _ (compatible I)

theorem saturation_globalIdeal (hJ : Compatible J) :
    saturation (globalIdeal J) = globalIdeal J := by
  rw [saturation, patches_globalIdeal J hJ]

theorem saturation_idempotent : saturation (saturation I) = saturation I :=
  saturation_globalIdeal _ (compatible I)

/-- Two cone ideals define the same affine rings by the same quotients
exactly when their saturations coincide. -/
theorem patches_eq_iff (K : ConeIdeal T d) :
    patches I = patches K ↔ saturation I = saturation K := by
  refine ⟨congrArg globalIdeal, fun he => ?_⟩
  rw [← patches_saturation I, he, patches_saturation K]

theorem patches_mono : Monotone (patches (T := T) (d := d)) :=
  fun A B h i => sup_le_sup_right (show A.toIdeal ≤ B.toIdeal from h)
    (Ideal.span {X i - 1})

theorem globalIdeal_mono : Monotone (globalIdeal (T := T) (d := d)) :=
  fun _ _ h => Ideal.homogeneousCore_mono _ (iInf_mono h)

/-- Saturated ideals and compatible patch ideals determine each other
and the correspondence preserves inclusions. -/
@[expose] def saturatedEquivCompatible (T : Type*) [CommRing T] (d : ℕ) :
    {I : ConeIdeal T d // saturation I = I} ≃o {J : Patches T d // Compatible J} where
  toFun I := ⟨patches I.val, compatible I.val⟩
  invFun J := ⟨globalIdeal J.val, saturation_globalIdeal _ J.property⟩
  left_inv I := Subtype.ext I.property
  right_inv J := Subtype.ext (patches_globalIdeal _ J.property)
  map_rel_iff' := by
    intro I K
    change patches I.val ≤ patches K.val ↔ I.val ≤ K.val
    refine ⟨fun h => ?_, fun h => patches_mono h⟩
    have he : saturation I.val ≤ saturation K.val := globalIdeal_mono h
    rwa [I.property, K.property] at he

theorem commonZeros_saturation [Algebra ℂ T] :
    commonZeros (saturation I) = commonZeros I := by
  rw [← fibre_patches, patches_saturation, fibre_patches]

/-- Clearing the distinguished coordinate on the cone is equivalent to
membership in the corresponding normalized patch for a homogeneous polynomial. -/
theorem mem_patch_iff {P : MvPolynomial (Fin d) T} {n : ℕ} (hn : P.IsHomogeneous n)
    (i : Fin d) : P ∈ patches I i ↔ ∃ l : ℕ, X i ^ l * P ∈ I.toIdeal := by
  constructor
  · intro hp
    let K : Patches T d := fun _ => I.toIdeal
    have he : changePatch K i i P = 0 :=
      patch_le_ker I (J := K) (j := i) le_rfl i hp
    rw [changePatch_homogeneous _ _ _ hn] at he
    have hg := congrArg ((algebraMap (Ring K i) (Intersection K i i) (coord K i i)) ^ n * ·) he
    rw [← mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul, mul_zero] at hg
    exact inclusion_eq_zero_iff.mp hg
  · rintro ⟨l, hl⟩
    have hi : Ideal.Quotient.mk (patches I i) (X i) = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (normalized I i)
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr (le_patch I i hl)
    rwa [map_mul, map_pow, hi, one_pow, one_mul, Ideal.Quotient.eq_zero_iff_mem] at he

/-- The coordinate-power condition works for arbitrary elements, including
sums of different degrees. -/
theorem mem_saturation_iff (P : MvPolynomial (Fin d) T) :
    P ∈ (saturation I).toIdeal ↔ ∀ i : Fin d, ∃ l : ℕ, X i ^ l * P ∈ I.toIdeal := by
  constructor
  · intro hp i
    let K : Patches T d := fun _ => I.toIdeal
    have h : (saturation I).toIdeal ≤ RingHom.ker (inclusion K i i) := by
      refine (le_iff_homogeneous _ _).mpr ?_
      intro n Q hn hQ
      exact inclusion_eq_zero_iff.mpr
        ((mem_patch_iff I hn i).mp (globalIdeal_le (patches I) i hQ))
    exact inclusion_eq_zero_iff.mp (show inclusion K i i P = 0 from h hp)
  · intro hp
    apply (mem_iff_homogeneousComponent_mem (saturation I).isHomogeneous P).mpr
    intro n
    have hn := homogeneousComponent_isHomogeneous n P
    apply (mem_globalIdeal_iff (patches I) hn).mpr
    intro i
    obtain ⟨l, hl⟩ := hp i
    refine (mem_patch_iff I hn i).mpr ⟨l, ?_⟩
    have he : homogeneousComponent (l + n) (X i ^ l * P) =
        X i ^ l * homogeneousComponent n P := by
      simp_rw [← MvPolynomial.decomposition.decompose'_apply]
      exact DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule (Fin d) T)
        (i := l) (j := n) (b := P) (a := X i ^ l) (isHomogeneous_X_pow i l)
    rw [← he]
    exact homogeneousComponent_mem_of_mem I.isHomogeneous hl _

/-- The irrelevant ideal of the standard grading is generated by the variables. -/
theorem irrelevant_eq_idealOfVars :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin d) T)).toIdeal =
      idealOfVars (Fin d) T := by
  refine le_antisymm ((HomogeneousIdeal.toIdeal_irrelevant_le _).mpr ?_) (Ideal.span_le.mpr ?_)
  · intro n hn P hp
    change P ∈ idealOfVars (Fin d) T
    rw [← pow_one (idealOfVars (Fin d) T), mem_pow_idealOfVars_iff]
    have hP : P.IsHomogeneous n := hp
    intro x hx
    rw [Finsupp.degree_apply, ← hP.degree_eq_sum_deg_support hx]
    exact hn
  · rintro _ ⟨i, rfl⟩
    exact HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule (Fin d) T)
      (show 0 < 1 by decide) (isHomogeneous_X T i)

/-- The ordinary irrelevant-ideal power criterion, without Noetherianity
of the coefficient ring. Only finite generation of the irrelevant ideal
is used to produce a single exponent. -/
theorem mem_saturation_iff_irrelevant (P : MvPolynomial (Fin d) T) :
    P ∈ (saturation I).toIdeal ↔ ∃ n : ℕ,
      ∀ Q ∈ (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin d) T)).toIdeal ^ n,
        Q * P ∈ I.toIdeal := by
  rw [mem_saturation_iff, irrelevant_eq_idealOfVars]
  constructor
  · intro hp
    let K := I.toIdeal.colon ({P} : Set (MvPolynomial (Fin d) T))
    have hK : idealOfVars (Fin d) T ≤ K.radical := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      obtain ⟨l, hl⟩ := hp i
      refine ⟨l, Submodule.mem_colon.mpr ?_⟩
      rintro _ (rfl : _ = P)
      exact hl
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hK (fg_idealOfVars _ _)
    exact ⟨n, fun _ hQ => Submodule.mem_colon.mp (hn hQ) _ rfl⟩
  · rintro ⟨n, hn⟩ i
    exact ⟨n, hn _ (Ideal.pow_mem_pow (Ideal.subset_span (mem_range_self i)) n)⟩

end UniformSkoda.Embedded.Homogeneous
