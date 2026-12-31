module

public import UniformSkoda.MongeAmpere.Statement
public import UniformSkoda.Polarization.Statement

/-!
# Theorem 1.4 from the polarization

Reuse the graph and absolute section constructions of Theorem 1.3,
including the existence of immersions for all high powers.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra
open UniformSkoda.Polarization

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {d n : ℕ} (π : Z ⟶ (curve p).toScheme) [IsProper π]
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n π]

omit [IsProper π] in
private theorem relative_bound {e : Z ⟶ Space ℂ d} {m : ℕ} (hm : 0 < m)
    (hc : ∀ q, q ≠ p → IsConnected (projectiveFibre π e q))
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1)))
    (f : Z ⟶ (ambient p d).toScheme) [IsClosedImmersion f] (hf : family f = π)
    (he : ∀ q, fibre f q = projectiveFibre π e q)
    {s : R} {A : CurveChart s} (hA : A.chart 0 = p) (h : Estimate f A n m) : Bound f A n m := by
  obtain ⟨hs, _⟩ := smooth_dimension_of_spec (n := 1) (T := ℂ) (B := R) inferInstance
  have : SmoothOfRelativeDimension n (family f) := by rw [hf]; infer_instance
  apply h.bound f hA hm
  · intro q hq
    rw [he]
    exact hc _ hq
  · rw [toComplex, ← family_comp, hf]
    exact hη

section
variable (e : Z ⟶ Space ℂ d) [IsImmersion e]

/-- Theorem 1.4 with a fixed absolute immersion. -/
theorem theorem_1_4_absolute
    (h : e ≫ projection ℂ d = complexBase π)
    (m : ℕ) (hm : 0 < m) (hc : ∀ q, q ≠ p → IsConnected (projectiveFibre π e q))
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ f : Z ⟶ (ambient p d).toScheme, IsClosedImmersion f ∧ family f = π ∧
      (∀ q, fibre f q = projectiveFibre π e q) ∧
      (∀ (q : ComplexPoint R) (x : ground ⟶ Z), x ≫ affineBase π = basePoint q →
        ∀ P, x ≫ embedding f = point q P ↔ x ≫ e = point (AlgHom.id ℂ ℂ) P) ∧
      ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧ Bound f A n m := by
  obtain ⟨f, hfc, hf, he, hx, s, A, hA, h0, hu⟩ := theorem_1_3_absolute π e h m hm hc hη
  exact ⟨f, hfc, hf, he, hx, s, A, hA, h0, relative_bound π hm hc hη f hf he hA hu⟩

end

variable {ι : Type} {L : Bundle Z ι}

/-- Theorem 1.4 with no projective embedding given in advance. -/
theorem theorem_1_4_polarized (hL : L.Ample) (hc : ∀ q, q ≠ p → ConnectedFibre π q)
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
          Bound f A n m := by
  obtain ⟨s, A, hA, h0, he, hu⟩ := theorem_1_3_polarized π hL hc hη
  refine ⟨s, A, hA, h0, he, ?_⟩
  intro m hm d e hi he
  obtain ⟨f, hfc, hf, he', hx, h⟩ := hu m hm d e hi he
  exact ⟨f, hfc, hf, he', hx,
    relative_bound π hm (fun q hq => (hc q hq).projective e he) hη f hf he' hA h⟩

end UniformSkoda.Punctured
