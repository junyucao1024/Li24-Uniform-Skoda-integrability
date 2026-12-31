module

public import UniformSkoda.Punctured.ComplexFibre
public import UniformSkoda.Reduction.AlgebraicFamily
import UniformSkoda.Intrinsic.SectionUnique
import UniformSkoda.Intrinsic.SectionValue

/-!
# Finite pole order on bounded projective charts

For the comparison of Fubini–Study metrics in Li §3.2 one needs a
bound uniform along the entire punctured family. On each fixed affine
projective chart, use properness over the punctured curve to write a
regular function as a polynomial divided by a power of the parameter.
On bounded normalized vectors the numerator remains bounded even at
the marked point of the base.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Set Metric
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open scoped Topology

namespace UniformSkoda.Punctured.ComplexFibre

attribute [local instance] MvPolynomial.gradedAlgebra affineSectionAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {d : ℕ}
    (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π)
    [IsProper π] [IsImmersion e] {W : Z.Opens} {i : Fin d}

omit [IsProper π] [IsImmersion e] in
private theorem chart_graph (i : Fin d) :
    chart (embedding (graph π e he)) i = e ⁻¹ᵁ standard ℂ i := by
  rw [chart, embedding_graph, ← changeBase_preimage_standard (algebraMap ℂ R) i,
    ← Scheme.Hom.comp_preimage, graphOverBase_coordinates]

/-- A regular function on a chart of the original family coincides with
an ambient polynomial after clearing a power of the base coordinate. -/
theorem section_polynomial (hs : p s = 0) (r : Γ(Z,W)) (hw : e ⁻¹ᵁ standard ℂ i ≤ W) :
    ∃ (k : ℕ) (P : MvPolynomial (Fin d) R),
      ∀ q : ComplexPoint R, q s ≠ 0 → ∀ x : ComplexFibre π q,
        toProjective e he x ∈ patch i →
          SchemePoint.value r x.val * (q s) ^ k =
            ComplexPoint.polynomialPoint q (lift i (toProjective e he x)) P := by
  let f := graph π e he
  let V := originalChart f hs i
  have hv : V.val ≤ W := (originalChart_le f hs i).trans ((chart_graph e he i).le.trans hw)
  obtain ⟨k, P, hP⟩ := sectionValue_clear f hs i V (originalChart_eq f hs i)
    ((Z.presheaf.map (homOfLE hv).op).hom r)
  refine ⟨k, P, ?_⟩
  intro q hq x hi
  have hx : x.val.hom ≫ embedding f = point q (toProjective e he x) :=
    (graph_coordinates π e he q x.val.hom x.property _).mpr (point_toProjective e he x).symm
  have hxV : x.val.base ∈ V.val :=
    (originalChart_eq f hs i).ge (SchemePoint.mem_domain hx hq hi)
  have h := congrArg (x.val.evalAt hxV) hP
  rw [map_mul, map_pow, ← SchemePoint.value_of_mem hxV, ← SchemePoint.value_of_mem hxV,
    ← SchemePoint.value_of_mem hxV, SchemePoint.value_restrict _ _ hxV,
    SchemePoint.value_sectionValue hx hi _ hxV,
    SchemePoint.value_sectionValue hx hi _ hxV, ComplexPoint.polynomialPoint_C] at h
  exact h

private theorem continuous_polynomial (P : MvPolynomial (Fin d) R) :
    Continuous (fun z : ComplexPoint R × Vec d =>
      ComplexPoint.polynomialPoint z.1 z.2 P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [ComplexPoint.polynomialPoint_C]
    exact (ComplexPoint.continuous_eval a).comp continuous_fst
  | add P Q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X P i hp =>
    simp only [map_mul, ComplexPoint.polynomialPoint_X]
    exact hp.mul ((continuous_apply i).comp continuous_snd)

private theorem polynomial_bound (A : CurveChart s) (P : MvPolynomial (Fin d) R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 (0 : ℂ), ∀ v : Vec d, ‖v‖ ≤ 1 →
      ‖ComplexPoint.polynomialPoint (A.chart t) v P‖ ≤ C := by
  obtain ⟨δ, hδ, hu⟩ := nhds_basis_closedBall.mem_iff.mp (A.chart.open_source.mem_nhds A.zero)
  have hc := (isCompact_closedBall (0 : ℂ) δ).image_of_continuousOn
    (A.chart.continuousOn.mono hu)
  obtain ⟨D, hD⟩ := (hc.prod (isCompact_closedBall (0 : Vec d) 1)).exists_bound_of_continuousOn
    (continuous_polynomial P).continuousOn
  refine ⟨max 1 D, lt_max_of_lt_left zero_lt_one, ?_⟩
  filter_upwards [closedBall_mem_nhds (0 : ℂ) hδ] with t ht
  intro v hv
  exact (hD (A.chart t, v) ⟨mem_image_of_mem _ ht, mem_closedBall_zero_iff.mpr hv⟩).trans
    (le_max_right _ _)

/-- A single pole order and one constant for every point above every
small punctured parameter whose normalized coordinates have norm ≤ 1. -/
theorem section_pole_bound (A : CurveChart s) (hs : p s = 0)
    (r : Γ(Z,W)) (hw : e ⁻¹ᵁ standard ℂ i ≤ W) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ x : ComplexFibre π (A.chart t), toProjective e he x ∈ patch i →
        ‖lift i (toProjective e he x)‖ ≤ 1 →
        ‖SchemePoint.value r x.val‖ * ‖t‖ ^ k ≤ C := by
  obtain ⟨k, P, hp⟩ := section_polynomial e he hs r hw
  obtain ⟨C, hc, hb⟩ := polynomial_bound A P
  refine ⟨k, C, hc, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hb,
    eventually_nhdsWithin_of_eventually_nhds (A.chart.open_source.mem_nhds A.zero)] with t ht h hA
  intro x hi hv
  have ha := A.parameter t hA
  have hq : A.chart t s ≠ 0 := ha.symm ▸ (show t ≠ 0 from ht)
  have heq := hp _ hq x hi
  rw [ha] at heq
  rw [← norm_pow, ← norm_mul, heq]
  exact h _ hv

end UniformSkoda.Punctured.ComplexFibre
