module

public import UniformSkoda.MongeAmpere.Metric
public import UniformSkoda.Intrinsic.ParamValue
public import UniformSkoda.Intrinsic.Potential

/-!
# One analytic structure for different embeddings of the same fibre

At a point, the regular coordinates of one projective immersion
extend holomorphically in the affine patch of another. This transfers
both the parametrizations and their analytic left inverses.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme
open UniformSkoda.Punctured UniformSkoda.Punctured.ComplexFibre

namespace UniformSkoda.Punctured.ComplexFibre

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}
  {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {d d' n : ℕ}
  (e : Z ⟶ Space ℂ d) [IsPreimmersion e] (he : e ≫ projection ℂ d = complexBase π)
  (f : Z ⟶ Space ℂ d') (hf : f ≫ projection ℂ d' = complexBase π)
  {x : ComplexFibre π q} {i : Fin d} {j : Fin d'}

local notation "E" => toProjective (q := q) e he
local notation "F" => toProjective (q := q) f hf

theorem extend_regular (hi : E x ∈ patch i) {U : Z.Opens}
    (s : Γ(Z, U)) (hs : x.val.base ∈ U) :
    ∃ g : Vec d → ℂ, AnalyticAt ℂ g (lift i (E x)) ∧
      ∀ᶠ y in 𝓝 x, g (lift i (E y)) = SchemePoint.value s y.val := by
  have heq : ∀ᶠ y in 𝓝 x,
      SchemePoint.map e y.val = SchemePoint.ofProjective (E y) :=
    .of_forall fun y => SchemePoint.ext (point_toProjective e he y).symm
  obtain ⟨g, hg, h⟩ := SchemePoint.exists_analytic_value e heq (fun _ => 1)
    continuous_subtypeVal.continuousAt hi s hs
  have h1 (y : ComplexFibre π q) (hy : E y ∈ patch i) :
      Paper.directAffine i (1, E y) = lift i (E y) :=
    Function.update_eq_self_iff.mpr (lift_self hy).symm
  refine ⟨g, by rwa [h1 x hi] at hg, ?_⟩
  filter_upwards [h, (continuous_toProjective e he).continuousAt.eventually
    ((open_patch i).eventually_mem hi)] with y hy hy'
  rwa [h1 y hy'] at hy

/-- Extend the normalized coordinates of any other projective morphism
as an analytic map on an ambient neighborhood of the given point. -/
theorem extend_lift (hi : E x ∈ patch i) (hj : F x ∈ patch j) :
    ∃ g : Vec d → Vec d', AnalyticAt ℂ g (lift i (E x)) ∧
      ∀ᶠ y in 𝓝 x, g (lift i (E y)) = lift j (F y) := by
  have hmap (y : ComplexFibre π q) :
      SchemePoint.map f y.val = SchemePoint.ofProjective (F y) :=
    SchemePoint.ext (point_toProjective f hf y).symm
  have hmem : x.val.base ∈ f ⁻¹ᵁ standard ℂ j := by
    change (SchemePoint.map f x.val).base ∈ standard ℂ j
    rw [hmap]
    exact (SchemePoint.ofProjective_mem _ _).mpr hj
  choose g hg heq using fun k => extend_regular e he hi
    ((f.app (standard ℂ j)).hom (sectionMap ℂ j (MvPolynomial.X k))) hmem
  refine ⟨fun v k => g k v, AnalyticAt.pi hg, ?_⟩
  filter_upwards [eventually_all.mpr heq, (continuous_toProjective f hf).continuousAt.eventually
    ((open_patch j).eventually_mem hj)] with y hy hy'
  funext k
  rw [hy, ← SchemePoint.value_map, hmap]
  exact SchemePoint.value_coordinate hy' k

variable {c : OpenPartialHomeomorph (ComplexFibre π q) (MongeAmpere.Space n)}

theorem analytic_value (hc : MongeAmpere.Adapted E c)
    {z : MongeAmpere.Space n} (hz : z ∈ c.target)
    {U : Z.Opens} (s : Γ(Z, U)) (hs : (c.symm z).val.base ∈ U) :
    AnalyticAt ℂ (fun w => SchemePoint.value s (c.symm w).val) z := by
  obtain ⟨i, hi, ha, -⟩ := hc z hz
  obtain ⟨g, hg, heq⟩ := extend_regular e he hi s hs
  exact (hg.comp_of_eq ha rfl).congr ((c.symm.continuousAt hz).eventually heq)

variable [IsPreimmersion f]

theorem adapted_change (hc : MongeAmpere.Adapted E c) :
    MongeAmpere.Adapted F c := by
  intro z hz
  obtain ⟨i, hi, ha, g, hg, hgi⟩ := hc z hz
  obtain ⟨j, hj⟩ := Projective.cover (F (c.symm z))
  obtain ⟨a, ha', hae⟩ := extend_lift e he f hf hi hj
  obtain ⟨b, hb, hbe⟩ := extend_lift f hf e he hj hi
  have hcont := c.symm.continuousAt hz
  refine ⟨j, hj, (ha'.comp_of_eq ha rfl).congr (hcont.eventually hae),
    g ∘ b, hg.comp_of_eq hb hbe.self_of_nhds, ?_⟩
  filter_upwards [hgi, hcont.eventually hbe] with w hw hw'
  exact (congrArg g hw').trans hw

theorem compatible_change [ChartedSpace (MongeAmpere.Space n) (ComplexFibre π q)]
    (h : MongeAmpere.Compatible n E) : MongeAmpere.Compatible n F :=
  ⟨continuous_toProjective f hf, fun x => adapted_change e he f hf (h.2 x)⟩

end UniformSkoda.Punctured.ComplexFibre
