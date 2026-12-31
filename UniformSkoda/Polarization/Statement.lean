module

public import UniformSkoda.Polarization

/-!
# A statement independent of the construction of the embedding

The only test for a map to be induced by sections uses preimages of
the standard affine opens and pullback of their regular functions.
The estimate works for every fixed projective immersion, including all
the ones obtained from the indicated line bundle.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Polarization.Bundle
attribute [local instance] MvPolynomial.gradedAlgebra

variable {Z : Scheme.{0}} {ι : Type} {L : Bundle Z ι} {d m : ℕ}

/-- On the nonvanishing locus of the i-th section, the pullback of
`Xⱼ/Xᵢ` multiplied by that section is the j-th section. -/
@[expose] def Induces (v : Fin d → L.Section m) (e : Z ⟶ Space ℂ d) : Prop :=
  ∀ i, ∃ h : e ⁻¹ᵁ standard ℂ i = (v i).locus, ∀ j k,
    res (Z.basicOpen_le ((v i).val k)) ((v i).val k) *
      res ((v i).le_locus k) (e.appLE (standard ℂ i) (v i).locus h.ge
        (sectionMap ℂ i (MvPolynomial.X j))) =
    res (Z.basicOpen_le ((v i).val k)) ((v j).val k)

theorem Embedding.induces {σ : Z ⟶ ground} (e : L.Embedding σ m) :
    Induces e.sections e.map := by
  intro i
  refine ⟨projectiveMap_preimage _ _ _ _, ?_⟩
  intro j k
  rw [projectiveMap_ratio]
  exact (e.sections i).mul_ratio (e.sections j) k _ _

end UniformSkoda.Polarization.Bundle

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra
open UniformSkoda.Polarization

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {ι : Type} {L : Bundle Z ι} {n : ℕ}
    (π : Z ⟶ (curve p).toScheme) [IsProper π]
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n π]

/-- Theorem 1.3 with no projective embedding given in advance. -/
theorem theorem_1_3_polarized (hL : L.Ample) (hc : ∀ q, q ≠ p → ConnectedFibre π q)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, ∃ (d : ℕ) (v : Fin d → L.Section m) (e : Z ⟶ Space ℂ d),
        IsImmersion e ∧ e ≫ projection ℂ d = complexBase π ∧ Bundle.Induces v e) ∧
      ∀ m : ℕ, 0 < m → ∀ (d : ℕ) (e : Z ⟶ Space ℂ d),
        IsImmersion e → e ≫ projection ℂ d = complexBase π →
        ∃ f : Z ⟶ (ambient p d).toScheme, IsClosedImmersion f ∧ family f = π ∧
          (∀ q, fibre f q = projectiveFibre π e q) ∧
          (∀ (q : ComplexPoint R) (x : ground ⟶ Z), x ≫ affineBase π = basePoint q →
            ∀ P, x ≫ embedding f = point q P ↔ x ≫ e = point (AlgHom.id ℂ ℂ) P) ∧
          Estimate f A n m := by
  obtain ⟨hs, hr⟩ := smooth_dimension_of_spec (n := 1) (T := ℂ) (B := R) inferInstance
  obtain ⟨s, A, hA, h0⟩ := CurveChart.exists_of_smooth p (hr p.prime)
  refine ⟨s, A, hA, h0, ?_, ?_⟩
  · filter_upwards [embeddings π hL] with m he
    obtain ⟨e⟩ := he
    exact ⟨e.d, e.sections, e.map, e.immersion, e.projection_eq, e.induces⟩
  · intro m hm d e hi he
    exact ⟨graph π e he, inferInstance, family_graph π e he, fibre_graph π e he,
      graph_coordinates π e he, theorem_1_3_absolute_parameter π e he A hA m hm
        (fun q hq => (hc q hq).projective e he) hη⟩

end UniformSkoda.Punctured
