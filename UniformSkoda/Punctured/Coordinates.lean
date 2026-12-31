module

public import UniformSkoda.Punctured.Pullback
public import UniformSkoda.Proj.BaseChangeProjection

/-!
# Complex points under restriction to a principal open

The polynomial representing a normalized affine function is evaluated
at exactly the same projective vector after base change. This identifies
the fibres on the two bases as subsets of a single projective space.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {d : ℕ}

section
variable (R) {T : Type} [CommRing T] [Algebra ℂ T] [Algebra R T] [IsScalarTower ℂ R T]
    (q : ComplexPoint T)

theorem changeAffine_atChart {P : Point d} {i : Fin d} (hi : P ∈ patch i) :
    (atChart q hi).comp (changeAffine (algebraMap R T) i) = atChart (q.restrict R) hi := by
  apply RingHom.ext
  intro x
  obtain ⟨g, rfl⟩ := normalize_surjective R i x
  rw [RingHom.comp_apply, changeAffine_normalize, atChart_apply, atChart_apply,
    ComplexPoint.polynomialPoint_map]

/-- A complex line is unchanged by a restriction on its base point. -/
theorem point_changeBase (P : Point d) :
    point q P ≫ changeBase (algebraMap R T) d = point (q.restrict R) P := by
  obtain ⟨i, hi⟩ := Projective.cover P
  rw [point_eq q hi, point_eq (q.restrict R) hi, pointAt, pointAt, Category.assoc,
    awayι_changeBase, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    changeAffine_atChart]

end

variable {p : ComplexPoint R} {s : R} (hs : p s = 0)

include hs in
theorem changeBase_range (d : ℕ) :
    Set.range (changeBase (algebraMap R (Localization.Away s)) d) ⊆ (ambient p d).ι.opensRange := by
  rw [Scheme.Opens.opensRange_ι]
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, ambient, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, changeBase_projection,
    Scheme.Hom.comp_apply]
  apply basicOpen_le_curve p hs
  let y := projection (Localization.Away s) d x
  have h : PrimeSpectrum.comap (algebraMap R (Localization.Away s)) y ∈
      Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away s))) := ⟨y, rfl⟩
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away s) s] at h
  exact h

/-- The projective space over `D(s)` maps into projective space over
the complement of the single marked point. -/
@[expose] def intoAmbient (d : ℕ) : Space (Localization.Away s) d ⟶ (ambient p d).toScheme :=
  IsOpenImmersion.lift (ambient p d).ι (changeBase (algebraMap R (Localization.Away s)) d)
    (changeBase_range hs d)

@[reassoc] theorem intoAmbient_ι (d : ℕ) :
    intoAmbient hs d ≫ (ambient p d).ι = changeBase (algebraMap R (Localization.Away s)) d :=
  IsOpenImmersion.lift_fac _ _ _

theorem intoAmbient_projection (d : ℕ) :
    intoAmbient hs d ≫ (ambient p d).ι ≫ projection R d =
      projection (Localization.Away s) d ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s))) := by
  rw [intoAmbient_ι_assoc, changeBase_projection]

variable {Z : Scheme.{0}} (f : Z ⟶ (ambient p d).toScheme)

theorem fibre_intoAmbient (q : ComplexPoint (Localization.Away s)) :
    ProjectiveScheme.fibre (restricted f (intoAmbient hs d)) q = fibre f (q.restrict R) := by
  apply fibre_restricted
  intro P
  rw [intoAmbient_ι, point_changeBase]

theorem fibre_at {A : CurveChart s} {t : ℂ} (ht : t ∈ A.chart.source) (hn : t ≠ 0) :
    ProjectiveScheme.fibre (restricted f (intoAmbient hs d)) (A.away t) =
      fibre f (A.chart t) := by
  rw [fibre_intoAmbient, A.restrict_away t ht hn]

theorem away_ne_marked (q : ComplexPoint (Localization.Away s)) (hs : p s = 0) :
    q.restrict R ≠ p :=
  fun he => ComplexPoint.restrict_away_ne_zero s q (he ▸ hs)

end UniformSkoda.Punctured
