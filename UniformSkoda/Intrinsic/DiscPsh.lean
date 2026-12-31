module

public import UniformSkoda.Intrinsic.Potential
public import PshLines.FirstPass.HarmonicDiscPsh
import UniformSkoda.Proj.Fibre
import UniformSkoda.Reduction.Etale
import UniformSkoda.TransportPsh

/-!
# Compact complex fibres and tests on open discs

Li §§1, 3.2. For a proper family with an immersion in projective
space, pass to a principal open of the punctured curve containing the
chosen base point. The complex fibre is compact by the homogeneous
equations of the closed graph. The intrinsic circle tests imply actual
plurisubharmonicity of the corrected potential on each disc.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set PshLines
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured.ComplexFibre

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {d : ℕ}
    (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π)

include he in
theorem compactSpace_of_immersion [IsProper π] [IsImmersion e] (hq : q ≠ p) :
    CompactSpace (ComplexFibre π q) := by
  obtain ⟨r, hr⟩ : ∃ r, q r ≠ p r := by
    by_contra! h
    exact hq (AlgHom.ext h)
  let s := r - algebraMap ℂ R (p r)
  have hs : p s = 0 := by simp [s]
  have hqs : q s ≠ 0 := by simpa [s, sub_ne_zero] using hr
  obtain ⟨Q, hQ⟩ := ComplexPoint.exists_point_away s q hqs
  have hc := ProjectiveScheme.isCompact_fibre (restricted (graph π e he) (intoAmbient hs d)) Q
  rw [fibre_intoAmbient, hQ, fibre_graph] at hc
  have : CompactSpace ↑(projectiveFibre π e q) := isCompact_iff_compactSpace.mp hc
  exact (projectiveHomeomorph e he).symm.compactSpace

variable {e he} {m : ℕ} {t : ℂ} {u : ComplexFibre π q → EReal}
    {x : ℂ → ComplexFibre π q} {U : Set ℂ}

theorem HolomorphicOn.comp_differentiable (hx : HolomorphicOn x U)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    HolomorphicOn (x ∘ g) (g ⁻¹' U) := by
  refine ⟨hx.1.comp hg.continuous.continuousOn (fun _ hz => hz), ?_⟩
  intro V r z hz h
  exact (hx.2 V r (g z) hz h).comp z (hg z)

/-- The chart need only contain the image of the disc under test.
In particular, this applies after shrinking a disc around any point. -/
theorem Normalized.pshOn_lift (hu : Normalized e he m t u) (hU : IsOpen U)
    (hx : HolomorphicOn x U) {i : Fin d}
    (hi : ∀ z ∈ U, toProjective e he (x z) ∈ patch i) :
    PlurisubharmonicOn (fun z => u (x z) +
      ((fsPotential m (lift i (toProjective e he (x z))) / logLength t : ℝ) : EReal)) U := by
  apply psh_of_circleSubmeanOn_lines hU
  · intro z _
    exact ((add_le_add_left (hu.nonpos (x z)) _).trans_lt (by simp [EReal.coe_lt_top])).ne
  · exact upperSemicontinuousOn_add_coe ((upperSemicontinuousOn_univ_iff.mpr hu.1).comp
      hx.1 (mapsTo_univ _ _))
      ((continuousOn_fsPotential (hx.differentiableOn_lift hU e he hi).continuousOn
        (fun z hz => lift_ne_zero (hi z hz)) m).div_const _)
  · intro a b
    let g := fun z : ℂ => a + z • b
    have hg : Differentiable ℂ g := by unfold g; fun_prop
    exact hu.2.2 _ (hU.preimage hg.continuous) _ (hx.comp_differentiable hg) i
      (fun _ hz => hi _ hz)

end UniformSkoda.Punctured.ComplexFibre
