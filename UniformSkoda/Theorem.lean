module

public import UniformSkoda.Fibre
public import UniformSkoda.Reduction.AlgebraicModel
import UniformSkoda.Descent.Algebraic

/-!
# Yang Li's uniform Skoda estimate

Theorem 1.3 of Analysis & PDE 17 (2024), 2247–2256. Work locally on a smooth affine
complex curve around its marked point. A regular local coordinate can
be chosen on the curve before fixing the degeneration. On the principal
open where this coordinate does not vanish, take the homogeneous
equations in the embedding by a power of the polarization. Smoothness
and relative dimension are imposed on the original affine charts.
No statement about the central fibre or any chosen model is required.
-/

public section
noncomputable section

open Set MeasureTheory KaehlerDifferential
open scoped ENNReal

namespace UniformSkoda
open Reduction Reduction.Projective

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Theorem 1.3 in any fixed regular parameter. The form is a generator
of the top exterior power of algebraic differentials, with equal
restrictions on the intersection rings. Its measure is given by (2).
Both the integral and the disc tests are on the original projective fibre. -/
theorem theorem_1_3 {s : R} (A : CurveChart s) {d k n : ℕ}
    (F : AlgebraicFamily s d k) (m : ℕ) (hm : 0 < m)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (F.fibre q)) (η : F.Trivialization (n + 1)) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
      ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.U ∧
        IsProbabilityMeasure (η.measure A t) ∧
        η.measure A t (F.fibre (A.away t))ᶜ = 0 ∧
        ∀ u : Point d → EReal, Normalized (F.fibre (A.away t)) m t u →
          (∫⁻ x in F.fibre (A.away t), Skoda.exponentialWeight α (u x) ∂η.measure A t) ≤
            ENNReal.ofReal C :=
  η.projective_of_estimate A m hm (Descent.algebraic A F m hm hs hr hc η)

/-- Independent chartwise proof using direct propagation in the ramified atlas. -/
theorem theorem_1_3_direct {s : R} (A : CurveChart s) {d k n : ℕ}
    (F : AlgebraicFamily s d k) (m : ℕ) (hm : 0 < m)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (F.fibre q)) (η : F.Trivialization (n + 1)) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
      ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.U ∧
        IsProbabilityMeasure (η.measure A t) ∧
        η.measure A t (F.fibre (A.away t))ᶜ = 0 ∧
        ∀ u : Point d → EReal, Normalized (F.fibre (A.away t)) m t u →
          (∫⁻ x in F.fibre (A.away t), Skoda.exponentialWeight α (u x) ∂η.measure A t) ≤
            ENNReal.ofReal C := by
  have hd := F.add_one_le_ambient A hs hr hc
  exact η.projective_estimate A m hm (Nat.sub_sub_self hd)
    (F.submersive_of_smooth (Nat.add_sub_of_le hd) hs hr) hc

/-- Marked-curve form of Theorem 1.3. Starting with a smooth affine
complex curve and its marked point, choose a coordinate. Every family
on the deleted curve restricts to the principal open of that coordinate.
The constants may depend on the chosen family and its fixed data. -/
theorem theorem_1_3_at [Algebra.Smooth ℂ R] (p : ComplexPoint R)
    (hp : Module.rankAtStalk Ω[R⁄ℂ] p.prime = 1) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 ∧
    ∀ {d k n : ℕ} (F : AlgebraicFamily s d k) (m : ℕ), 0 < m →
      (∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i)) →
      (∀ i (q : ComplexPoint (patchRing F.polynomial i)),
        Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n) →
      (∀ q, IsConnected (F.fibre q)) → ∀ η : F.Trivialization (n + 1),
      ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
        ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.U ∧
          IsProbabilityMeasure (η.measure A t) ∧
          η.measure A t (F.fibre (A.away t))ᶜ = 0 ∧
          ∀ u : Point d → EReal, Normalized (F.fibre (A.away t)) m t u →
            (∫⁻ x in F.fibre (A.away t), Skoda.exponentialWeight α (u x) ∂η.measure A t) ≤
              ENNReal.ofReal C := by
  obtain ⟨s, A, ha, hs⟩ := CurveChart.exists_of_smooth p hp
  exact ⟨s, A, ha, hs, fun F m => theorem_1_3 A F m⟩

end UniformSkoda
