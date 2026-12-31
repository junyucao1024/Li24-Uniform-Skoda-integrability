module

public import UniformSkoda.Polarization.Chosen
public import UniformSkoda.Polarization.Subcover

/-!
# Theorem 1.3 starting from an ample line bundle

An arbitrary cover by affine trivializations is allowed. The ample
bundle produces projective embeddings in all high degrees. Every fixed
embedding by its sections gives Li's estimate on the given family,
with the measure of (2) and metric rescaled as in (1).
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory
open scoped Topology
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Polarization.Bundle

variable {X : Scheme.{0}} {ι : Type} {L : Bundle X ι}
    {σ : X ⟶ ground} {m : ℕ}

/-- The normalized coordinate functions are preserved by extending
the sections from a finite subcover to every given frame. -/
theorem Subcover.generates (C : L.Subcover) {s : C.bundle.Section m}
    (h : s.Generates σ) : (C.extend s).Generates σ := by
  obtain ⟨b, t, ht⟩ := h
  refine ⟨b, fun j => C.extend (t j), ?_⟩
  simp_rw [fun j => C.ratio_extend s (t j)]
  exact Section.surjective_res σ (C.locus_extend s) ht

/-- The algebraic construction of the embedding in Li §1. No sections
or embedding are assumed in advance. -/
theorem Ample.eventually_embedding (h : L.Ample) (σ : X ⟶ ground)
    [QuasiSeparatedSpace X] [LocallyOfFiniteType σ] :
    ∀ᶠ m : ℕ in atTop, Nonempty (Embedding L σ m) := by
  let C := h.subcover
  filter_upwards [(C.ample h).eventually_generating_finite σ] with m hm
  obtain ⟨d, s, hc, ha, hg⟩ := hm
  exact embedding_of_generating_cover σ (fun i => C.extend (s i))
    (by simp_rw [C.locus_extend]; exact hc)
    (fun i => by rw [C.locus_extend]; exact ha i)
    (fun i => C.generates (hg i))

end UniformSkoda.Polarization.Bundle

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra
open UniformSkoda.Polarization

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {ι : Type} {L : Bundle Z ι} {n : ℕ}
    (π : Z ⟶ (curve p).toScheme) [IsProper π]
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]

theorem embeddings (hL : L.Ample) :
    ∀ᶠ m : ℕ in atTop, Nonempty (L.Embedding (complexBase π) m) := by
  have := locallyOfFiniteType_complexBase π
  have := quasiSeparated_of_proper π
  exact hL.eventually_embedding (complexBase π)

variable [SmoothOfRelativeDimension n π]

/-- Li, Theorem 1.3. The input consists of the proper smooth family
on the full punctured curve, an ample bundle, connected complex fibres
and a trivialization of the absolute canonical bundle. The constants
are chosen for each fixed Fubini–Study metric, before the small fibre
and the normalized potential. -/
theorem theorem_1_3_ample (hL : L.Ample) (hc : ∀ q, q ≠ p → ConnectedFibre π q)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (L.Embedding (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ e : L.Embedding (complexBase π) m,
        Estimate (polarizedGraph π e) A n m := by
  obtain ⟨s, A, hA, h0, h⟩ := theorem_1_3_sections π L hc hη
  exact ⟨s, A, hA, h0, embeddings π hL, h⟩

/-- The same normalized measures work before and after arbitrary
holomorphic base changes, including ramified ones. -/
theorem theorem_1_3_ample_baseChange (hL : L.Ample)
    (hc : ∀ q, q ≠ p → ConnectedFibre π q)
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (L.Embedding (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ e : L.Embedding (complexBase π) m,
        ∃ μ : ℂ → Measure (Point e.d), ∀ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 → φ 0 = 0 →
          (¬ ∀ᶠ z in 𝓝 (0 : ℂ), φ z = 0) → ∀ b : ℝ, 0 < b →
            BaseChangeEstimate (polarizedGraph π e) A n m μ φ b := by
  obtain ⟨s, A, hA, h0, hE, h⟩ := theorem_1_3_ample π hL hc hη
  exact ⟨s, A, hA, h0, hE, fun m hm e => (h m hm e).all_baseChanges⟩

end UniformSkoda.Punctured
