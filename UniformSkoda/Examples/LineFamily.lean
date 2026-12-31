module

public import UniformSkoda.Examples.PointFamily
public import UniformSkoda.Punctured.ComplexFibre
public import UniformSkoda.Polarization.Bundle

/-!
# A proper polarized family on the punctured affine line

Use the identity of the punctured complex line. Its relative dimension
is zero and every complex fibre consists of one point before any choice
of a projective embedding. The total space is a principal affine open,
so the trivial line bundle is ample.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open UniformSkoda.Reduction UniformSkoda.ProjectiveScheme UniformSkoda.Punctured

namespace UniformSkoda.Examples.Line

/-- The original base ring, before deleting the marked point. -/
abbrev R := Polynomial ℂ

/-- Evaluation at zero in the polynomial coordinate. -/
abbrev p : ComplexPoint R := UniformSkoda.Examples.Point.origin

/-- The total space is the punctured line. -/
abbrev Z := (curve p).toScheme

/-- A family with one point in each fibre. -/
abbrev π : Z ⟶ (curve p).toScheme := 𝟙 _

theorem smooth_base :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  change RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap ℂ R)
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1))

theorem proper : IsProper π := by unfold π; infer_instance

theorem smooth : SmoothOfRelativeDimension 0 π := by unfold π; infer_instance

theorem ideal_origin : p.prime.asIdeal = Ideal.span {Polynomial.X} := by
  change RingHom.ker (Polynomial.evalRingHom (0 : ℂ)) = _
  rw [Polynomial.ker_evalRingHom, map_zero, sub_zero]

/-- The complement of the origin is the single principal affine open
where the coordinate is invertible. -/
theorem curve_eq_basicOpen :
    curve p = (PrimeSpectrum.basicOpen Polynomial.X : (Spec (.of R)).Opens) := by
  ext x
  change x ≠ p.prime ↔ Polynomial.X ∉ (x : PrimeSpectrum R).asIdeal
  constructor
  · intro h hx
    have hmax : p.prime.asIdeal.IsMaximal :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal p.prime).mp (isClosed_marked p)
    apply h
    apply PrimeSpectrum.ext
    apply Eq.symm
    apply hmax.eq_of_le x.isPrime.ne_top
    rw [ideal_origin]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hx
  · rintro h rfl
    exact h UniformSkoda.Examples.Point.origin_parameter

theorem affine : IsAffine Z := by
  change IsAffineOpen (curve p)
  rw [curve_eq_basicOpen]
  exact IsAffineOpen.Spec_basicOpen _

theorem basePoint_range (q : ComplexPoint R) (hq : q ≠ p) :
    Set.range (basePoint q) ⊆ Set.range (curve p).ι := by
  rw [Scheme.Opens.range_ι, curve_eq_basicOpen]
  rintro _ ⟨x, rfl⟩
  rw [Subsingleton.elim x (⊥ : PrimeSpectrum ℂ)]
  change q Polynomial.X ≠ 0
  exact fun he => hq (Polynomial.algHom_ext (he.trans UniformSkoda.Examples.Point.origin_parameter.symm))

/-- The unique complex point of the fibre, constructed by the open
immersion lifting property. -/
@[expose] def fibrePoint (q : ComplexPoint R) (hq : q ≠ p) : ComplexFibre π q :=
  ⟨⟨IsOpenImmersion.lift (curve p).ι (basePoint q) (basePoint_range q hq)⟩, by
    rw [affineBase, π, Category.id_comp]
    exact IsOpenImmersion.lift_fac _ _ _⟩

@[expose, instance_reducible] def unique_fibre (q : ComplexPoint R) (hq : q ≠ p) : Unique (ComplexFibre π q) where
  default := fibrePoint q hq
  uniq x := by
    apply Subtype.ext
    apply SchemePoint.ext
    apply (cancel_mono (affineBase π)).mp
    exact x.property.trans (fibrePoint q hq).property.symm

theorem connected (q : ComplexPoint R) (hq : q ≠ p) : ConnectedFibre π q := by
  let := unique_fibre q hq
  unfold ConnectedFibre
  infer_instance

/-- The original family stays a one-point family in any system of
projective coordinates over the complex numbers. -/
theorem projectiveFibre_singleton {d : ℕ} (e : Z ⟶ Space ℂ d)
    (he : e ≫ projection ℂ d = complexBase π) (q : ComplexPoint R) (hq : q ≠ p) :
    projectiveFibre π e q = {ComplexFibre.toProjective e he (fibrePoint q hq)} := by
  let := unique_fibre q hq
  rw [← ComplexFibre.range_toProjective e he]
  ext P
  constructor
  · rintro ⟨x, rfl⟩
    rw [Subsingleton.elim x (fibrePoint q hq)]
    exact Set.mem_singleton _
  · rintro rfl
    exact ⟨_, rfl⟩

/-- Trivial polarization on the single affine chart. -/
@[expose] def L : Polarization.Bundle Z Unit where
  U _ := ⊤
  cover := by simp
  affine _ := by
    let := affine
    exact isAffineOpen_top _
  g _ _ := 1
  change _ _ _ _ _ _ _ := by simp

/-- The global unit section of the trivial polarization. -/
@[expose] def unitSection : L.Section 1 where
  val _ := 1
  agree i j W hi hj := by
    have he : (L.g i j).val = 1 := rfl
    simp only [he, map_one, one_pow, one_mul]

theorem unit_locus : unitSection.locus = ⊤ := by
  change (⨆ i : Unit, Z.basicOpen (1 : Γ(Z, L.U i))) = ⊤
  simp only [Scheme.basicOpen_one, L.cover]

theorem ample : L.Ample := by
  let := affine
  refine ⟨inferInstance, fun x => ⟨1, one_pos, unitSection, ?_, ?_⟩⟩
  · rw [unit_locus]
    trivial
  · rw [unit_locus]
    exact isAffineOpen_top _

end UniformSkoda.Examples.Line
