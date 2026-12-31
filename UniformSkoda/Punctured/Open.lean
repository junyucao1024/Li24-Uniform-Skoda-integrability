module

public import UniformSkoda.Proj.Fibre

/-!
# The original punctured curve and projective family

Take the complement of the marked closed point in the given smooth
affine curve. Projective coordinates are given on that whole complement,
before any choice of a regular parameter. The base need not be a
principal open.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open UniformSkoda.Reduction UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] (p : ComplexPoint R)

theorem isClosed_marked : IsClosed ({p.prime} : Set (PrimeSpectrum R)) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    (RingHom.ker_isMaximal_of_surjective p.toRingHom fun z => ⟨algebraMap ℂ R z, p.commutes z⟩)

/-- The original affine curve with just the marked point removed. -/
@[expose] def curve : (Spec (.of R)).Opens :=
  ⟨({p.prime} : Set (PrimeSpectrum R))ᶜ, (isClosed_marked p).isOpen_compl⟩

/-- Relative projective space over the punctured curve. -/
abbrev ambient (d : ℕ) : (Space R d).Opens :=
  projection R d ⁻¹ᵁ curve p

/-- The projection to the punctured curve. -/
abbrev project (d : ℕ) : (ambient p d).toScheme ⟶ (curve p).toScheme :=
  projection R d ∣_ curve p

theorem basicOpen_le_curve {s : R} (hs : p s = 0) :
    (PrimeSpectrum.basicOpen s : (Spec (.of R)).Opens) ≤ curve p := by
  intro x hx
  change x ≠ p.prime
  intro h
  subst x
  exact hx (show s ∈ p.prime.asIdeal from hs)

variable {p} {d : ℕ} {Z : Scheme.{0}} (f : Z ⟶ (ambient p d).toScheme)

/-- The map to projective space over the original (unpunctured) curve. -/
abbrev embedding : Z ⟶ Space R d := f ≫ (ambient p d).ι

/-- The family over the punctured curve. -/
abbrev family : Z ⟶ (curve p).toScheme := f ≫ project p d

/-- The base map viewed over `Spec R`, without extending the family. -/
abbrev toBase : Z ⟶ Spec (.of R) := structureMap (embedding f)

/-- The complex structure map of the total space. -/
abbrev toComplex : Z ⟶ ground := toBase f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R))

/-- The original complex points of the projective fibre. -/
abbrev fibre (q : ComplexPoint R) := ProjectiveScheme.fibre (embedding f) q

theorem family_comp : family f ≫ (curve p).ι = toBase f := by
  rw [family, project, Category.assoc, morphismRestrict_ι, toBase, structureMap,
    embedding, Category.assoc]

theorem toBase_smooth {n : ℕ} [SmoothOfRelativeDimension n (family f)] :
    SmoothOfRelativeDimension n (toBase f) := by
  rw [← family_comp]
  have h : SmoothOfRelativeDimension (n + 0) (family f ≫ (curve p).ι) := inferInstance
  exact h

end UniformSkoda.Punctured
