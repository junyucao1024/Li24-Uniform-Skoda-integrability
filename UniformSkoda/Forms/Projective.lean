module

public import UniformSkoda.Forms.Volume
public import UniformSkoda.Reduction.ProjectiveModel

/-!
# The projectively embedded family over a parameter disc

The analytic part of Li's Theorem 1.3. All data are on the original
family. Its equations may be arbitrary at zero. In particular we
construct the modification, the ramified atlas and the measure in (2)
inside the proof. Algebraic forms on principal open sets are treated
separately via their Kähler differentials.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory Metric TopologicalSpace
open scoped Manifold ContDiff

namespace UniformSkoda.Reduction

universe u v

/-- Produce a modification from a system of equations with specified
support and total dimension. Both smoothness conditions concern only
the original punctured space. -/
theorem modification_of_equations
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {d c n : ℕ}
    (ψ : E ≃L[ℂ] (Fin d → ℂ)) (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t)
    (hd : d - c = n) (J : AnalyticManifold.IdealSheaf M) (hJ : J.support = S)
    (hr : S \ {x | t x = 0} ⊆ J.regularLocus)
    (ha : HasAdaptedCharts ψ (S \ {x | t x = 0}) c) :
    Nonempty (Modification M S t n) := by
  subst S n
  exact exists_modification ψ ht J hr ha

namespace Projective.Equations

variable {U : Opens ℂ} {d k c n : ℕ} (D : Equations U d k)

/-- A smooth modification with monomial parameter exists already under
the punctured affine Jacobian criterion. -/
theorem modification (hd : d - c = n) (h : D.JacobianCondition c) :
    Nonempty (Modification (bundle U d) D.zeroLocus parameter n) := by
  obtain ⟨J, hJ, hr, ha⟩ := D.exists_ideal h
  exact modification_of_equations (ContinuousLinearEquiv.refl ℂ (Vec d))
    (contMDiff_parameter U d) hd J hJ hr ha

/-- Analytic projective form of Theorem 1.3. The ambient equations are
homogeneous and holomorphic over a base chart. There is no assumption
on vanishing orders or volume bounds, and the volume is constructed as
the unique one satisfying the formula for the given form. -/
theorem estimate [MeasurableSpace D.zeroLocus] [BorelSpace D.zeroLocus]
    (m : ℕ) (hm : 0 < m) (Ω : CanonicalForm (bundle U d) D.zeroLocus parameter (n + 1))
    (h0 : (0 : ℂ) ∈ U) (hd : d - c = n + 1) (h : D.JacobianCondition c)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsConnected ((D.fsFamily m hm).fibre s)) :
    Ω.Estimate (D.fsFamily m hm) := by
  obtain ⟨B⟩ := D.modification hd h
  exact B.estimate _ Ω (contMDiff_parameter U d) (D.fsFamily_parameter m hm)
    (D.fsFamily_proper m hm h0) hc (D.fsFamily_hasFrames m hm)

end Projective.Equations
end UniformSkoda.Reduction
