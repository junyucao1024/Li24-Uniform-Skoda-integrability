module

public import UniformSkoda.Punctured.ComplexFibreImmersion

/-!
# Holomorphic curves tested by regular functions

To check the complex derivative of every regular function along a
curve at one point, it suffices to use sections on one affine open.
For a preimmersion, surjectivity on stalks transfers the derivative
test from the ambient scheme to the given scheme.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter Topology
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured.SchemePoint

variable {Z Y : Scheme.{0}} {z : ℂ}

/-- At a point of a complex curve, every local regular function has
a complex derivative after pullback. -/
@[expose] def HolomorphicAt (x : ℂ → SchemePoint Z) (z : ℂ) : Prop :=
  ∀ V : Z.Opens, ∀ r : Γ(Z, V), (x z).base ∈ V →
    DifferentiableAt ℂ (fun w => value r (x w)) z

namespace HolomorphicAt

variable {x : ℂ → SchemePoint Z}

/-- The fraction formula on principal opens reduces the local test
to the ring of a single affine open. -/
theorem of_affine {U : Z.Opens} (hU : IsAffineOpen U) (hx : (x z).base ∈ U)
    (hd : ∀ r : Γ(Z, U), DifferentiableAt ℂ (fun w => value r (x w)) z) :
    HolomorphicAt x z := by
  intro V r hv
  obtain ⟨s, hs, hz⟩ := hU.exists_basicOpen_le (V := V) ⟨_, hv⟩ hx
  have hn := (value_ne_zero_iff s (x z)).mpr hz
  obtain ⟨n, a, he⟩ := value_fraction hU s hs r
  refine ((hd a).div ((hd s).pow n) (pow_ne_zero n hn)).congr_of_eventuallyEq ?_
  filter_upwards [(hd s).continuousAt.eventually_ne hn] with w hw
  exact he (x w) ((value_ne_zero_iff s (x w)).mp hw)

/-- Composing a holomorphic curve with a scheme morphism preserves
the derivative test. -/
theorem map (hx : HolomorphicAt x z) (e : Z ⟶ Y) :
    HolomorphicAt (SchemePoint.map e ∘ x) z := by
  intro V r hv
  simp only [Function.comp_apply, value_map]
  exact hx _ _ hv

/-- In a subscheme, each regular function agrees locally with the
pullback of an ambient regular function. -/
theorem of_map (e : Z ⟶ Y) [IsPreimmersion e] (hc : ContinuousAt x z)
    (hd : HolomorphicAt (SchemePoint.map e ∘ x) z) :
    HolomorphicAt x z := by
  intro U r hu
  obtain ⟨s, hs⟩ := e.stalkMap_surjective (x z).base (Z.presheaf.germ U _ hu r)
  obtain ⟨W, hw, a, ha⟩ := Y.presheaf.exists_germ_eq s
  rw [← ha, Scheme.Hom.germ_stalkMap_apply] at hs
  obtain ⟨V, hv, i, j, hr⟩ :=
    Z.presheaf.germ_eq (x z).base (show (x z).base ∈ e ⁻¹ᵁ W from hw) hu _ _ hs
  refine (hd W a hw).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually ((isOpen_locus V).eventually_mem hv)] with w h
  change value r (x w) = value a (SchemePoint.map e (x w))
  rw [value_map, ← value_restrict i _ h, ← value_restrict j _ h]
  exact congrArg (fun v : Γ(Z, V) => value v (x w)) hr.symm

attribute [local instance] MvPolynomial.gradedAlgebra

variable {d : ℕ} {i : Fin d} {P : ℂ → Point d}

private theorem polynomial {v : ℂ → Vec d} (hv : DifferentiableAt ℂ v z)
    (F : MvPolynomial (Fin d) ℂ) :
    DifferentiableAt ℂ (fun w => ComplexPoint.polynomialPoint (AlgHom.id ℂ ℂ) (v w) F) z := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [ComplexPoint.polynomialPoint_C]
    exact differentiableAt_const _
  | add F G hF hG =>
    simp only [map_add]
    exact hF.add hG
  | mul_X F j hF =>
    simp only [map_mul, ComplexPoint.polynomialPoint_X]
    exact hF.mul (differentiableAt_pi.mp hv j)

/-- On a projective chart it suffices to differentiate the vector of
normalized coordinates. -/
theorem of_projective (hc : ContinuousAt P z) (hi : P z ∈ patch i)
    (hd : DifferentiableAt ℂ (fun w => lift i (P w)) z) :
    HolomorphicAt (ofProjective ∘ P) z := by
  refine of_affine (affine_standard ℂ i) ((ofProjective_mem (P z) i).mpr hi) ?_
  intro r
  obtain ⟨F, rfl⟩ := sectionMap_surjective ℂ i r
  refine (polynomial hd F).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually ((open_patch i).eventually_mem hi)] with w hw
  exact value_ofProjective hw F

/-- Conversely, the coordinates on a projective chart are themselves
regular functions there. -/
theorem differentiableAt_lift (hd : HolomorphicAt (ofProjective ∘ P) z)
    (hc : ContinuousAt P z) (hi : P z ∈ patch i) :
    DifferentiableAt ℂ (fun w => lift i (P w)) z := by
  refine differentiableAt_pi.mpr fun j => ?_
  refine (hd _ (sectionMap ℂ i (MvPolynomial.X j))
    ((ofProjective_mem (P z) i).mpr hi)).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually ((open_patch i).eventually_mem hi)] with w hw
  exact (value_coordinate hw j).symm

end HolomorphicAt
end UniformSkoda.Punctured.SchemePoint
