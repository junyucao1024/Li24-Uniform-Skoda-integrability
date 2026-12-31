module

public import UniformSkoda.Punctured.ComplexFibreProjective

/-!
# Affine tests for continuity on complex points

Every regular function is locally a quotient of functions on any
chosen affine neighbourhood. This reduces continuity into the complex
point space to continuity of functions from one affine ring around
each point. Applied to the standard charts it recovers the usual
topology on projective space.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter Topology
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured.SchemePoint

variable {Z : Scheme.{0}} {U V : Z.Opens}

/-- A regular function on a principal open is evaluated as a fraction
in the larger affine chart. -/
theorem value_fraction (hU : IsAffineOpen U) (s : Γ(Z, U)) (h : Z.basicOpen s ≤ V)
    (r : Γ(Z, V)) :
    ∃ (n : ℕ) (a : Γ(Z, U)), ∀ x : SchemePoint Z, x.base ∈ Z.basicOpen s →
      value r x = value a x / value s x ^ n := by
  have := hU.isLocalization_basicOpen s
  let i := homOfLE (Z.basicOpen_le s)
  let k := homOfLE h
  obtain ⟨n, a, he⟩ := IsLocalization.Away.surj s ((Z.presheaf.map k.op).hom r)
  refine ⟨n, a, fun x hx => ?_⟩
  apply (eq_div_iff (pow_ne_zero n ((value_ne_zero_iff s x).mpr hx))).mpr
  rw [← value_restrict k r hx, ← value_restrict i s hx, ← value_restrict i a hx,
    value_of_mem hx, value_of_mem hx, value_of_mem hx, ← map_pow, ← map_mul]
  exact congrArg (x.evalAt hx) he

/-- It suffices to test sections of one affine ring at each point. -/
theorem continuous_of_affine {B : Type*} [TopologicalSpace B] {f : B → SchemePoint Z}
    (h : ∀ b, ∃ U : Z.Opens, IsAffineOpen U ∧ (f b).base ∈ U ∧
      ∀ r : Γ(Z, U), ContinuousAt (fun y => value r (f y)) b) :
    Continuous f := by
  apply continuous_iff.mpr
  intro V b hb
  obtain ⟨U, hU, hx, hc⟩ := h b
  obtain ⟨s, hs, hbs⟩ := hU.exists_basicOpen_le (V := V) ⟨_, hb⟩ hx
  have hn := (value_ne_zero_iff s (f b)).mpr hbs
  have hloc : ∀ᶠ y in 𝓝 b, (f y).base ∈ Z.basicOpen s :=
    ((hc s).eventually_ne hn).mono fun y hy => (value_ne_zero_iff s _).mp hy
  refine ⟨hloc.mono fun y hy => hs hy, fun r => ?_⟩
  obtain ⟨n, a, he⟩ := value_fraction hU s hs r
  exact ((hc a).div ((hc s).pow n) (pow_ne_zero n hn)).congr
    (hloc.mono fun y hy => (he _ hy).symm)

variable {d : ℕ} {i : Fin d} {P : Point d}

theorem continuousAt_lift_polynomial (hi : P ∈ patch i) (F : MvPolynomial (Fin d) ℂ) :
    ContinuousAt (fun Q => ComplexPoint.polynomialPoint (AlgHom.id ℂ ℂ) (lift i Q) F) P := by
  induction F using MvPolynomial.induction_on with
  | C z =>
    simp only [ComplexPoint.polynomialPoint_C]
    exact continuousAt_const
  | add F G hF hG =>
    simp only [map_add]
    exact hF.add hG
  | mul_X F j hF =>
    simp only [map_mul, ComplexPoint.polynomialPoint_X]
    exact hF.mul ((continuous_apply j).continuousAt.comp (continuousAt_lift hi))

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective representative determines a continuous scheme point
for the topology of all regular functions, including sections away
from the standard covering charts. -/
theorem continuous_ofProjective : Continuous (ofProjective (d := d)) := by
  apply continuous_of_affine
  intro P
  obtain ⟨i, hi⟩ := Projective.cover P
  refine ⟨_, affine_standard ℂ i, (ofProjective_mem P i).mpr hi, fun r => ?_⟩
  obtain ⟨F, rfl⟩ := sectionMap_surjective ℂ i r
  refine (continuousAt_lift_polynomial hi F).congr ?_
  filter_upwards [(open_patch i).eventually_mem hi] with Q hQ
  exact (value_ofProjective hQ F).symm

/-- The complex topology, restricted to points over `id : ℂ → ℂ`, is
precisely the usual quotient topology of complex lines. -/
theorem isEmbedding_ofProjective : IsEmbedding (ofProjective (d := d)) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp continuous_ofProjective) ?_⟩, ?_⟩
  · apply continuous_id_iff_le.mp
    exact @continuous_of_projective d (Point d)
      (TopologicalSpace.induced (ofProjective (d := d)) inferInstance) id continuous_induced_dom
  · intro P Q h
    exact point_injective (AlgHom.id ℂ ℂ) (congrArg SchemePoint.hom h)

end UniformSkoda.Punctured.SchemePoint
