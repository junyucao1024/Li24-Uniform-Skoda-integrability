module

public import UniformSkoda.OriginalMA
public import UniformSkoda.MongeAmpere.ChartSystem

/-!
# The two estimates in the same coordinates on the scheme fibre
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MeasureTheory Filter Set
open Stacks.Ample
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Punctured UniformSkoda.Polarization
open UniformSkoda.Canonical UniformSkoda.Connected
open scoped ENNReal Topology

namespace UniformSkoda.Original

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {n : ℕ} (π : Z ⟶ (curve p).toScheme)
    [SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))]
    [SmoothOfRelativeDimension n π] {L : Z.Modules} [IsInvertibleModule Z L]

/-- Apply Theorem 3.1 using the singular tests in Theorem 1.3.
For a fixed fibre the same Kähler potentials work for both estimates.
The constants and radius are chosen before the fibre. -/
theorem theorem_1_4_charts (hp : AlgebraicGeometry.IsProjective π)
    (hc : ∀ q (hq : q ≠ p), ConnectedSpace ↥(pullback π (puncturedPoint q hq)))
    (hη : Nonempty (SheafOfModules.unit Z.ringCatSheaf ≅
      (complexBase π).relativeDifferentialForms ((n + 1 : ℕ) : ℤ)))
    {s : R} (A : CurveChart s) (hA : A.chart 0 = p)
    {m : ℕ} (hm : 0 < m) (e : Sheaf.Embedding L (complexBase π) m) :
    ∃ δ α B C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < α ∧ 0 < B ∧ 0 < C ∧
      ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.chart.source ∧ A.chart t ≠ p ∧
        (∀ μ, EquationTwo π A n t μ ↔ μ = ComplexFibre.probability π A n t) ∧
        ∀ μ, EquationTwo π A n t μ →
          ComplexFibre.JointCharts e.map e.projection_eq n m t μ α B C := by
  obtain ⟨δ, α, B, hδ, hd, hα, hB, h⟩ := theorem_1_3_parameter π hp hc hη A hA hm e
  obtain ⟨r, hr, hreg⟩ := fibre_atlas (n := n) π hp hc A hA e
  obtain ⟨C, hC, hb⟩ := ComplexFibre.joint_charts (π := π) n hα hB
  refine ⟨min δ r, α, B, C, lt_min hδ hr, (min_le_left _ _).trans hd, hα, hB, hC, ?_⟩
  intro t ht hmin
  obtain ⟨htδ, htr⟩ := lt_min_iff.mp hmin
  obtain ⟨htA, htp, hprob, -, hu⟩ := h t ht htδ
  have hl : 0 < logLength t := neg_pos.mpr (Real.log_neg ht (htδ.trans_le hd))
  obtain ⟨hT, hK, hcon, ha⟩ := hreg t ht htr htp
  refine ⟨htA, htp, hprob, ?_⟩
  intro μ hμ
  have := hμ.1
  exact hb (ha μ hμ) hm hl (hu μ hμ)

end UniformSkoda.Original
