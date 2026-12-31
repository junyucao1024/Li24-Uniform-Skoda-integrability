module

public import UniformSkoda.Punctured.Estimate

/-!
# Direct propagation for the projective schemes

Use the independent estimate for the homogeneous equations. All the
conversions of graph tests, generators and measures are shared with
the proof by integration by parts.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set MeasureTheory KaehlerDifferential
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Embedded

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d n : ℕ} [Algebra.Smooth ℂ R]

theorem theorem_1_3_direct (A : CurveChart s) (J : Patches (Localization.Away s) d)
    (hJ : Compatible J) (m : ℕ) (hm : 0 < m)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (Ring J i))
    (hr : ∀ i (q : ComplexPoint (Ring J i)),
      Module.rankAtStalk Ω[Ring J i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (fibre J q)) (he : Nonempty (Generator J (n + 1))) :
    Estimate A J n m := by
  obtain ⟨k, F, rfl⟩ := exists_family hJ
  obtain ⟨η⟩ := he
  rw [fibre_patchIdeal F] at hc
  exact estimate_of_family A F (Paper.all_generators A F hs hr hc
    (Paper.theorem_1_3_direct A F m hm hs hr hc (generatorsEquiv F η)))

end UniformSkoda.Embedded

namespace UniformSkoda.ProjectiveScheme
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {s : R} {d n : ℕ} {Z : Scheme.{0}}
    (f : Z ⟶ Space (Localization.Away s) d) [IsClosedImmersion f]

theorem theorem_1_3_direct [Algebra.Smooth ℂ R] [SmoothOfRelativeDimension n (structureMap f)]
    (A : CurveChart s) (m : ℕ) (hm : 0 < m)
    (hc : ∀ q, IsConnected (fibre f q)) (he : Nonempty (Generator f (n + 1))) :
    Estimate f A n m := by
  refine (estimate_iff f A n m).mpr (Embedded.theorem_1_3_direct A (ideals f) (compatible f)
    m hm (fun i => (smooth_chart f (n := n) i).1)
    (fun i q => (smooth_chart f (n := n) i).2 q.prime) ?_
    ((nonempty_generator_iff f _).mp he))
  intro q
  rw [← fibre_eq]
  exact hc q

end UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra
open ProjectiveScheme

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {d n : ℕ} {Z : Scheme.{0}} (f : Z ⟶ (ambient p d).toScheme) [IsClosedImmersion f]

theorem theorem_1_3_parameter_direct [Algebra.Smooth ℂ R] [SmoothOfRelativeDimension n (family f)]
    (A : CurveChart s) (hA : A.chart 0 = p) (m : ℕ) (hm : 0 < m)
    (hc : ∀ q, q ≠ p → IsConnected (fibre f q))
    (he : Nonempty (GlobalGenerator (toComplex f) (n + 1))) : Estimate f A n m := by
  have hs : p s = 0 := by rw [← hA]; exact A.parameter _ A.zero
  have hdim : SmoothOfRelativeDimension n (structureMap (embedPart f hs)) :=
    embedPart_smooth f hs
  have hco (q : ComplexPoint (Localization.Away s)) :
      IsConnected (ProjectiveScheme.fibre (embedPart f hs) q) := by
    rw [embedPart, fibre_intoAmbient]
    exact hc _ (away_ne_marked q hs)
  exact of_principal_open f A hs (ProjectiveScheme.theorem_1_3_direct
    (embedPart f hs) A m hm hco (he.map (restrictGenerator f hs)))

end UniformSkoda.Punctured
