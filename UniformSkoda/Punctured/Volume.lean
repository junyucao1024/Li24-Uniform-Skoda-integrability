module

public import UniformSkoda.Punctured.Sections
public import UniformSkoda.Proj.Estimate

/-!
# Formula (2) on the original punctured family

All point and tangent evaluations below use the original scheme, its
affine opens, the prescribed embedding and the given global section.
The parameter determines an open on which a normalized coordinate
system is affine. No base change or resolution occurs in the definition
of the measure. Its agreement with evaluation on the restricted family
is a theorem.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set MeasureTheory
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra chartAlgebra affineSectionAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {d n a b : ℕ} {Z : Scheme.{0}} (f : Z ⟶ (ambient p d).toScheme)
    (A : CurveChart s) (η : GlobalGenerator (toComplex f) (n + 1))

/-- The original family in a punctured parameter neighbourhood. -/
@[expose] def locus : Set (ℂ × Point d) :=
  {z | z.1 ∈ A.chart.source ∧ z.1 ≠ 0 ∧ z.2 ∈ fibre f (A.chart z.1)}

/-- The top form evaluated on the ordered tangent frame of a
parametrization in a standard affine open of the given total space. -/
@[expose] def HasCoefficient (h : a + b + 1 = n + 1)
    (g : Ambient a b → ℂ × Point d) (w : Ambient a b) (c : ℂ) : Prop :=
  ∃ i : Fin d, (g w).2 ∈ patch i ∧
    ∃ (U : Z.affineOpens) (hU : U.val = domain f s i)
      (x : ComplexPoint (AffineSections (toComplex f) U))
      (v : Fin (n + 1) → TangentDerivation x),
    (∀ P, x (sectionValue f i U (hU.le.trans inf_le_right) P) =
      Paper.regularValue A i P (g w)) ∧
    (∀ P j, v j (sectionValue f i U (hU.le.trans inf_le_right) P) =
      fderiv ℂ (Paper.regularValue A i P ∘ g) w (ambientBasis h j)) ∧
    evalDifferential x v (η.form U) = c

/-- The raw positive measure of the relative form on a fibre, with
Cartesian Lebesgue normalization in the independent graph coordinates. -/
@[expose] def VolumeAt (t : ℂ) (ν : Measure (ℂ × Point d)) : Prop :=
  ν ({t} ×ˢ fibre f (A.chart t))ᶜ = 0 ∧
  ∀ {a b : ℕ} (h : a + b + 1 = n + 1) (g : Ambient a b → ℂ × Point d)
    (V : Set (Ambient a b)) (c : Ambient a b → ℂ),
    IsOpen V → InjOn g V → (∀ w ∈ V, g w ∈ locus f A ∧
      Paper.ProjectiveParam g w ∧ HasCoefficient f A η h g w (c w)) →
    GraphDensityAt ν Prod.fst t g V c

variable (hs : p s = 0)

theorem locus_eq : locus f A = ProjectiveScheme.punctured (embedPart f hs) A := by
  ext z
  change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _
  refine and_congr_right fun ht => and_congr_right fun hn => ?_
  constructor
  · intro hz
    exact ⟨A.away z.1, (Paper.above_iff A ht hn _).mpr rfl,
      by rw [embedPart, fibre_at hs f ht hn]; exact hz⟩
  · rintro ⟨q, hq, hz⟩
    rw [(Paper.above_iff A ht hn q).mp hq, embedPart, fibre_at hs f ht hn] at hz
    exact hz

variable [IsClosedImmersion f]

theorem hasCoefficient_iff (h : a + b + 1 = n + 1)
    (g : Ambient a b → ℂ × Point d) (w : Ambient a b) (c : ℂ) :
    HasCoefficient f A η h g w c ↔
      HasSectionCoefficient (embedPart f hs) A (restrictGenerator f hs η) h g w c := by
  constructor
  · rintro ⟨i, hi, U, hu, x, v, hx, hv, he⟩
    have hu' : U = originalChart f hs i := Subtype.ext (hu.trans (originalChart_eq f hs i).symm)
    subst U
    let φ := (sectionsEquiv f hs i).symm.toAlgHom
    refine ⟨i, hi, x.comp φ, fun j => (v j).pullback φ, ?_, ?_, ?_⟩
    · intro P
      exact (congrArg x (sectionsEquiv_symm_eval f hs i P)).trans (hx P)
    · intro P j
      exact (congrArg (v j) (sectionsEquiv_symm_eval f hs i P)).trans (hv P j)
    · refine (evalDifferential_pullForm φ x v _).trans ?_
      rw [restrictGenerator_form_symm]
      exact he
  · rintro ⟨i, hi, x, v, hx, hv, he⟩
    let φ := (sectionsEquiv f hs i).toAlgHom
    refine ⟨i, hi, originalChart f hs i, originalChart_eq f hs i,
      x.comp φ, fun j => (v j).pullback φ, ?_, ?_, ?_⟩
    · intro P
      exact (congrArg x (sectionsEquiv_eval f hs i P)).trans (hx P)
    · intro P j
      exact (congrArg (v j) (sectionsEquiv_eval f hs i P)).trans (hv P j)
    · rw [restrictGenerator_form] at he
      exact (evalDifferential_pullForm φ x v _).trans he

/-- No scalar correction is needed when shrinking the base without
changing the local parameter. -/
theorem volumeAt_iff {t : ℂ} (ht : t ∈ A.chart.source) (hn : t ≠ 0)
    (ν : Measure (ℂ × Point d)) :
    VolumeAt f A η t ν ↔
      ProjectiveScheme.VolumeAt (embedPart f hs) A (restrictGenerator f hs η) t (A.away t) ν := by
  have hf : ProjectiveScheme.fibre (embedPart f hs) (A.away t) = fibre f (A.chart t) :=
    fibre_at hs f ht hn
  simp only [VolumeAt, ProjectiveScheme.VolumeAt, hf, locus_eq f A hs, hasCoefficient_iff f A η hs]

end UniformSkoda.Punctured
