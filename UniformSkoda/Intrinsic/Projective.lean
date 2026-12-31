module

public import UniformSkoda.Intrinsic
public import UniformSkoda.Connected.SchemeEquiv
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# Theorem 1.3 with projectivity and connectedness of scheme fibres

Projectivity is a closed immersion into a finite projective space over
the punctured base (Stacks 01W8, clause 2). We use the proof of properness
from AxiomMath/Stacks. For the fibres over complex points, connectedness
is tested before passing to the ordinary topology.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter MeasureTheory
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Punctured UniformSkoda.Polarization
open UniformSkoda.Connected
open scoped ENNReal

namespace UniformSkoda.Intrinsic

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {n : ℕ} (π : Z ⟶ (curve p).toScheme)

/-- The scheme-theoretic assumption in the theorem below follows in
particular from Mathlib's geometric connectedness of a morphism. -/
theorem connected_of_geometric [GeometricallyConnected π] (q : ComplexPoint R) (hq : q ≠ p) :
    ConnectedSpace ↥(pullback π (puncturedPoint q hq)) :=
  GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd π (puncturedPoint q hq))

/-- Li §1 over a smooth affine curve. Both the projective morphism and
the connectedness assumption here refer to schemes. The inequality is
on the complex points of the original fibre, with the probability (2). -/
theorem theorem_1_3_projective
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n π] (hp : IsProjectiveMorphism π)
    {ι : Type} {L : Bundle Z ι} (hL : L.Ample)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (GlobalGenerator (complexBase π) (n + 1))) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
      (∀ᶠ m : ℕ in atTop, Nonempty (L.Embedding (complexBase π) m)) ∧
      ∀ m : ℕ, 0 < m → ∀ e : L.Embedding (complexBase π) m,
        ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
          ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
            ComplexFibre.CalabiYau π A n t (ComplexFibre.probability π A n t) ∧
            ∀ u : ComplexFibre π (A.chart t) → EReal,
              ComplexFibre.Normalized e.map e.projection_eq m t u →
              (∫⁻ x, Skoda.exponentialWeight α (u x) ∂ComplexFibre.probability π A n t) ≤
                ENNReal.ofReal C := by
  have := isProper_of_isProjectiveMorphism π hp
  exact theorem_1_3 π hL (fun q hq => (connectedFibre_iff_pullback π q hq).mpr (hc q hq)) hη

end UniformSkoda.Intrinsic
