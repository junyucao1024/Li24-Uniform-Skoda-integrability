module

public import UniformSkoda.Punctured.Coordinates
public import UniformSkoda.Proj.Away
public import UniformSkoda.Proj.GlobalForm

/-!
# Restricting the embedding and canonical form over the principal open

This is a restriction of the original scheme. In particular we identify
the image of every affine chart as an open subset of that scheme,
specified by the nonvanishing of the parameter and one homogeneous
coordinate.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open UniformSkoda.Reduction UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {d : ℕ} {Z : Scheme.{0}} (f : Z ⟶ (ambient p d).toScheme)
    (hs : p s = 0)

instance (d : ℕ) : IsOpenImmersion (intoAmbient hs d) := by
  have : IsOpenImmersion (intoAmbient hs d ≫ (ambient p d).ι) := by
    rw [intoAmbient_ι]
    infer_instance
  exact IsOpenImmersion.of_comp _ (ambient p d).ι

/-- The preimage of `D(s)` in the original family, presented by the
pullback of the original projective embedding. -/
abbrev part := pullback f (intoAmbient hs d)

/-- The open immersion back to the given scheme. -/
abbrev includePart : part f hs ⟶ Z := inclusion f (intoAmbient hs d)

/-- The closed immersion into the relative projective space over `D(s)`. -/
abbrev embedPart : part f hs ⟶ Space (Localization.Away s) d :=
  restricted f (intoAmbient hs d)

theorem includePart_embedding : includePart f hs ≫ embedding f =
    embedPart f hs ≫ changeBase (algebraMap R (Localization.Away s)) d := by
  rw [includePart, inclusion_embedding, intoAmbient_ι]

theorem intoAmbient_range (d : ℕ) :
    (intoAmbient hs d).opensRange =
      (ambient p d).ι ⁻¹ᵁ projection R d ⁻¹ᵁ PrimeSpectrum.basicOpen s := by
  have hr : (intoAmbient hs d ≫ (ambient p d).ι).opensRange =
      (changeBase (algebraMap R (Localization.Away s)) d).opensRange := by
    ext1
    change Set.range (intoAmbient hs d ≫ (ambient p d).ι) = Set.range _
    rw [intoAmbient_ι]
  rw [← opensRange_changeBase_away s d, ← hr, Scheme.Hom.opensRange_comp,
    Scheme.Hom.preimage_image_eq]

theorem includePart_range :
    (includePart f hs).opensRange = toBase f ⁻¹ᵁ PrimeSpectrum.basicOpen s := by
  rw [Scheme.Hom.opensRange_pullbackFst, intoAmbient_range]
  rfl

theorem includePart_chart (i : Fin d) :
    includePart f hs ⁻¹ᵁ chart (embedding f) i = chart (embedPart f hs) i := by
  rw [chart, ← Scheme.Hom.comp_preimage, includePart_embedding, Scheme.Hom.comp_preimage,
    changeBase_preimage_standard]

/-- The open of the original punctured scheme where `s ≠ 0` and `X i ≠ 0`. -/
@[expose] def domain (s : R) (i : Fin d) : Z.Opens :=
  (toBase f ⁻¹ᵁ PrimeSpectrum.basicOpen s) ⊓ chart (embedding f) i

theorem image_chart (i : Fin d) :
    includePart f hs ''ᵁ chart (embedPart f hs) i = domain f s i := by
  rw [← includePart_chart, Scheme.Hom.image_preimage_eq_opensRange_inf, includePart_range]
  rfl

theorem embedPart_smooth {n : ℕ} [SmoothOfRelativeDimension n (family f)] :
    SmoothOfRelativeDimension n (structureMap (embedPart f hs)) :=
  smooth_restricted f (intoAmbient hs d) (intoAmbient_projection hs d)

theorem includePart_toComplex :
    includePart f hs ≫ toComplex f =
      structureMap (embedPart f hs) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Localization.Away s))) :=
  inclusion_toComplex f (intoAmbient hs d) (intoAmbient_projection hs d)

variable [IsClosedImmersion f]

/-- Each standard affine chart of the restriction, as an affine open
of the original scheme. -/
abbrev originalChart (i : Fin d) : Z.affineOpens :=
  affineImage (includePart f hs) (chartOpen (embedPart f hs) i)

theorem originalChart_eq (i : Fin d) :
    (originalChart f hs i).val = domain f s i := image_chart f hs i

/-- Restrict the given form, using the actual isomorphism of sections
on an open immersion. -/
@[expose] def restrictGenerator {n : ℕ} (η : GlobalGenerator (toComplex f) n) :
    Generator (embedPart f hs) n :=
  η.restrict (includePart f hs) (embedPart f hs) (includePart_toComplex f hs)

end UniformSkoda.Punctured
