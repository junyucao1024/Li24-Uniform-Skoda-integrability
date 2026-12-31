module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Reading relative dimension on an affine chart

The scheme-theoretic definition of smoothness of relative dimension
`n` gives a cover by standard smooth morphisms of that relative dimension.
Localizing Kähler differentials computes their rank at every prime.
-/

public section
noncomputable section

open AlgebraicGeometry

namespace UniformSkoda.ProjectiveScheme

universe u

variable {T B : Type u} [CommRing T] [CommRing B] [Algebra T B] {n : ℕ}

/-- The rank on any prime above a standard smooth open. -/
theorem rank_on_standard [Algebra.Smooth T B] (b : B)
    (hs : RingHom.IsStandardSmoothOfRelativeDimension n
      ((algebraMap B (Localization.Away b)).comp (algebraMap T B)))
    (p : PrimeSpectrum B) (hp : b ∉ p.asIdeal) :
    Module.rankAtStalk Ω[B⁄T] p = n := by
  have hmem : p ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away b))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away b) b]
    exact hp
  obtain ⟨q, rfl⟩ := hmem
  have : Nontrivial (Localization.Away b) := q.nontrivial
  have : Algebra.IsStandardSmoothOfRelativeDimension n T (Localization.Away b) := by
    apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mp
    rw [IsScalarTower.algebraMap_eq T B (Localization.Away b)]
    exact hs
  have : Algebra.IsStandardSmooth T (Localization.Away b) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have he := IsLocalizedModule.isBaseChange (Submonoid.powers b) (Localization.Away b)
    (KaehlerDifferential.map T T B (Localization.Away b))
  rw [← Module.rankAtStalk_isBaseChange he q, Module.rankAtStalk_eq_finrank_of_free]
  change Module.finrank _ _ = n
  rw [Module.finrank, Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n,
    Cardinal.toNat_natCast]

/-- Smoothness and relative cotangent rank from the usual scheme condition. -/
theorem smooth_dimension_of_spec
    (h : SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom (algebraMap T B)))) :
    Algebra.Smooth T B ∧ ∀ p : PrimeSpectrum B, Module.rankAtStalk Ω[B⁄T] p = n := by
  have hs : Algebra.Smooth T B := by
    rw [← RingHom.smooth_algebraMap]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)
      (φ := CommRingCat.ofHom (algebraMap T B))).mp (SmoothOfRelativeDimension.smooth n _)
  refine ⟨hs, fun p => ?_⟩
  have hloc := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).mp h
  obtain ⟨s, he, h'⟩ := hloc
  have : ∃ b ∈ s, b ∉ p.asIdeal := by
    by_contra! habs
    exact p.isPrime.ne_top (top_unique (he ▸ (Ideal.span_le.mpr habs)))
  obtain ⟨b, hb, hp⟩ := this
  exact rank_on_standard b (h' b hb) p hp

end UniformSkoda.ProjectiveScheme
