module

public import UniformSkoda.Intrinsic.Measure
public import UniformSkoda.Intrinsic.Param
public import UniformSkoda.Intrinsic.SectionUnique
public import UniformSkoda.Intrinsic.SectionValue

/-!
# Identification of the intrinsic and projective coefficients

The polynomial test uses only functions pulled back from the ambient
scheme. These determine evaluation on the whole affine section ring
after clearing powers of the base parameter. This identifies the graph
coefficient with the evaluation in any affine open of the given scheme.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter Topology
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured
attribute [local instance] MvPolynomial.gradedAlgebra affineSectionAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R} {s : R}
    {Z : Scheme.{0}} {d n a b : ℕ} {f : Z ⟶ (ambient p d).toScheme} {A : CurveChart s}
    {g : Ambient a b → ℂ × Point d} {x : Ambient a b → SchemePoint Z} {w : Ambient a b}

namespace Corresponds

theorem hasCoefficient_iff_evaluates [IsClosedImmersion f] (hc : Corresponds f A g x w)
    (hs : p s = 0) (hg : Paper.ProjectiveParam g w)
    (hx : SchemePoint.ParamAt (Prod.fst ∘ g) x w)
    (η : GlobalGenerator (toComplex f) (n + 1)) (h : a + b + 1 = n + 1) (c : ℂ) :
    HasCoefficient f A η h g w c ↔ SchemePoint.Evaluates η x w (ambientBasis h) c := by
  constructor
  · rintro ⟨i, hi, U, hU, y, D, hy, hD, he⟩
    have hw : (x w).base ∈ U.val := hU.ge (hc.mem_domain hi)
    obtain ⟨c', z, F, hz, hF, h'⟩ := hx.exists_evaluatesIn hc.over_complex hw η (ambientBasis h)
    have hval := hc.value_eq hx.continuousAt hg.1 hi hU
    have heq : evalDifferential y D (η.form U) = evalDifferential z F (η.form U) := by
      refine evalDifferential_eq_of_sectionValue f hs i U hU y z D F ?_ ?_
        (sectionValue_parameter_ne_zero f hs i U hU y) η
      · intro P
        rw [hy, hz]
        exact (hval P).self_of_nhds.symm
      · intro P j
        rw [hD, hF, (hval P).fderiv_eq]
    exact SchemePoint.EvaluatesIn.evaluates (U := U) hw
      ⟨z, F, hz, hF, heq.symm.trans he⟩ hx hc.over_complex
  · intro hv
    obtain ⟨i, hi, _⟩ := hg.2
    have hU := originalChart_eq f hs i
    obtain ⟨z, F, hz, hF, he⟩ := hv (originalChart f hs i) (hU.ge (hc.mem_domain hi))
    have hval := hc.value_eq hx.continuousAt hg.1 hi hU
    refine ⟨i, hi, _, hU, z, F, ?_, ?_, he⟩
    · intro P
      exact (hz _).trans (hval P).self_of_nhds
    · intro P j
      rw [hF, (hval P).fderiv_eq]

private theorem evaluates_cast {σ τ : Z ⟶ ground} (hστ : σ = τ)
    (η : GlobalGenerator σ n) (v : Fin n → Ambient a b) (c : ℂ) :
    SchemePoint.Evaluates ((congrArg (fun u => GlobalGenerator u n) hστ).mp η) x w v c ↔
      SchemePoint.Evaluates η x w v c := by
  subst τ
  rfl

variable {π : Z ⟶ (curve p).toScheme} {e : Z ⟶ Space ℂ d}
    {he : e ≫ projection ℂ d = complexBase π}

theorem projective (hc : Corresponds (graph π e he) A g x w) :
    ∀ᶠ z in 𝓝 w, SchemePoint.map e (x z) = SchemePoint.ofProjective (g z).2 := by
  filter_upwards [hc] with z hz
  have hb : (x z).hom ≫ affineBase π = basePoint (A.chart (g z).1) := by
    rw [← graph_toBase π e he, toBase, structureMap, ← Category.assoc, hz.2.2, point_projection]
  exact SchemePoint.ext ((graph_coordinates π e he _ _ hb _).mp hz.2.2)

theorem param_iff [IsImmersion e] (hc : Corresponds (graph π e he) A g x w) :
    SchemePoint.ParamAt (Prod.fst ∘ g) x w ↔ Paper.ProjectiveParam g w :=
  SchemePoint.paramAt_iff_projective (r := Prod.fst ∘ g) (y := Prod.snd ∘ g) e hc.projective

theorem graph_coefficient_iff [IsProper π] [IsImmersion e]
    (hc : Corresponds (graph π e he) A g x w) (hs : p s = 0)
    (hx : SchemePoint.ParamAt (Prod.fst ∘ g) x w)
    (η : GlobalGenerator (complexBase π) (n + 1)) (h : a + b + 1 = n + 1) (c : ℂ) :
    HasCoefficient (graph π e he) A (ComplexFibre.graphGenerator e he η) h g w c ↔
      SchemePoint.Evaluates η x w (ambientBasis h) c :=
  (hc.hasCoefficient_iff_evaluates hs (hc.param_iff.mp hx) hx _ _ _).trans
    (evaluates_cast (graph_toComplex π e he).symm η _ _)

end Corresponds
end UniformSkoda.Punctured
