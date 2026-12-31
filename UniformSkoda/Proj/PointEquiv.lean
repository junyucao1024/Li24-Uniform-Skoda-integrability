module

public import UniformSkoda.Proj.Point

/-!
# The complex points of relative projective space

Above a fixed complex point of the base, morphisms from `Spec ℂ` into
the relative scheme are precisely complex lines. The proof uses the
affine open cover and the normalized coordinate ring maps.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.ProjectiveScheme
attribute [local instance] MvPolynomial.gradedAlgebra

variable {T : Type} [CommRing T] [Algebra ℂ T] {d : ℕ} {P : Point d} {i j : Fin d}
  (q : ComplexPoint T)

theorem preimage_point_standard (hj : P ∈ patch j) (i : Fin d) :
    point q P ⁻¹ᵁ standard T i = PrimeSpectrum.basicOpen (lift j P i) := by
  rw [point_eq q hj, pointAt, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ _ _ (mem_one T i) one_pos, SpecMap_preimage_basicOpen]
  have h : atChart q hj (Away.isLocalizationElem (mem_one T j) (mem_one T i)) =
      lift j P i := by
    have hh := atChart_apply q hj (X i)
    rw [ComplexPoint.polynomialPoint_X, normalize_X] at hh
    unfold Away.isLocalizationElem
    simp only [pow_one]
    exact hh
  exact congrArg PrimeSpectrum.basicOpen h

theorem point_mem_standard (x : ground) (P : Point d) (i : Fin d) :
    point q P x ∈ standard T i ↔ P ∈ patch i := by
  obtain ⟨j, hj⟩ := Projective.cover P
  rw [← Scheme.Hom.mem_preimage, preimage_point_standard q hj i]
  let x' : PrimeSpectrum ℂ := x
  change lift j P i ∉ x'.asIdeal ↔ _
  rw [Ideal.eq_bot_of_prime (I := x'.asIdeal), Ideal.mem_bot]
  exact lift_ne_zero_iff hj

theorem point_injective : Function.Injective (point (d := d) q) := by
  intro P Q h
  obtain ⟨i, hi⟩ := Projective.cover P
  have hi' : Q ∈ patch i := by
    rw [← point_mem_standard q default Q i, ← h, point_mem_standard]
    exact hi
  rw [point_fromSpec q hi, point_fromSpec q hi'] at h
  have he := affine_point_injective (affine_standard T i) h
  have hPQ : lift i P = lift i Q := by
    ext j
    have hv := ConcreteCategory.congr_hom he (sectionMap T i (X j))
    change (atSection q hi).hom _ = (atSection q hi').hom _ at hv
    rwa [atSection_eval, atSection_eval, ComplexPoint.polynomialPoint_X,
      ComplexPoint.polynomialPoint_X] at hv
  calc
    P = Projectivization.mk ℂ (lift i P) (lift_ne_zero hi) := (mk_lift hi).symm
    _ = Projectivization.mk ℂ (lift i Q) (lift_ne_zero hi') := by congr 1
    _ = Q := mk_lift hi'

theorem fromSpec_projection (T : Type) [CommRing T] (i : Fin d) :
    (affine_standard T i).fromSpec ≫ projection T d = Spec.map (standardBase T i) := by
  have : IsIso (standard T i).toSpecΓ := by
    rw [← (affine_standard T i).isoSpec_hom]
    infer_instance
  rw [← cancel_epi (standard T i).toSpecΓ, ← Category.assoc, IsAffineOpen.toSpecΓ_fromSpec,
    standard_projection]

theorem standardBase_apply (T : Type) [CommRing T] (i : Fin d) (a : T) :
    (standardBase T i).hom a = sectionMap T i (C a) := rfl

/-- A point on an affine chart is evaluation at the vector of its coordinates. -/
theorem atSection_surjective (φ : Γ(Space T d, standard T i) ⟶ CommRingCat.of ℂ)
    (hφ : standardBase T i ≫ φ = CommRingCat.ofHom q.toRingHom) :
    ∃ (P : Point d) (hi : P ∈ patch i), atSection q hi = φ := by
  let v : Vec d := fun l => φ.hom (sectionMap T i (X l))
  have hi : v i = 1 := by unfold v; rw [sectionMap_self, map_one]
  have hv : v ≠ 0 := fun h => one_ne_zero (hi.symm.trans (congrFun h i))
  let P := Projectivization.mk ℂ v hv
  have hP : P ∈ patch i := (mk_mem_patch_iff i v hv).mpr (by rw [hi]; exact one_ne_zero)
  have he : φ.hom.comp (sectionMap T i) = (q.polynomialPoint v).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change φ.hom (sectionMap T i (C a)) = q.polynomialPoint v (C a)
      rw [ComplexPoint.polynomialPoint_C]
      rw [← standardBase_apply]
      exact congrArg (fun g : CommRingCat.of T ⟶ CommRingCat.of ℂ => g.hom a) hφ
    · intro l
      change v l = q.polynomialPoint v (X l)
      rw [ComplexPoint.polynomialPoint_X]
  refine ⟨P, hP, ?_⟩
  ext a
  obtain ⟨b, rfl⟩ := sectionMap_surjective T i a
  rw [atSection_eval, show lift i P = v by rw [lift_mk, hi, inv_one, one_smul]]
  exact (DFunLike.congr_fun he b).symm

/-- Every morphism over the chosen base point comes from a projective point. -/
theorem point_surjective (y : ground ⟶ Space T d) (hy : y ≫ projection T d = basePoint q) :
    ∃ P : Point d, point q P = y := by
  have h : y default ∈ ⨆ i, standard T (d := d) i := by rw [iSup_standard]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  have hr : Set.range y ⊆ standard T i := by
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  obtain ⟨φ, rfl⟩ := exists_affine_point (affine_standard T i) y hr
  rw [Category.assoc, fromSpec_projection, ← Spec.map_comp, basePoint] at hy
  obtain ⟨P, hP, rfl⟩ := atSection_surjective q φ (Spec.map_injective hy)
  exact ⟨P, point_fromSpec q hP⟩

/-- Bijection with all scheme-valued points over the fixed base point. -/
@[expose] def pointEquiv (d : ℕ) :
    Point d ≃ {y : ground ⟶ Space T d // y ≫ projection T d = basePoint q} :=
  Equiv.ofBijective (fun P => ⟨point q P, point_projection q P⟩)
    ⟨fun _ _ h => point_injective q (congrArg Subtype.val h),
      fun y => (point_surjective q y.val y.property).imp (fun _ h => Subtype.ext h)⟩

end UniformSkoda.ProjectiveScheme
