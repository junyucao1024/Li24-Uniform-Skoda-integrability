module

public import UniformSkoda.Punctured.ComplexDiscAt

/-!
# Intrinsic holomorphic discs in a complex fibre

For Li §1, a curve in the original fibre is continuous and all regular
functions on their respective domains pull back to holomorphic functions.
Every holomorphic vector of projective representatives gives such a
curve through a projective immersion. Conversely, on each standard
chart the normalized representative of an intrinsic holomorphic disc
is differentiable over the complex numbers.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter Topology
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured.ComplexFibre

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {d : ℕ}

/-- Intrinsic holomorphic discs, using the topology and structure sheaf
of the original scheme. No projective coordinates enter this condition. -/
@[expose] def HolomorphicOn (x : ℂ → ComplexFibre π q) (U : Set ℂ) : Prop :=
  ContinuousOn x U ∧ ∀ V : Z.Opens, ∀ r : Γ(Z, V), ∀ z ∈ U, (x z).val.base ∈ V →
    DifferentiableAt ℂ (fun w => SchemePoint.value r (x w).val) z

variable {x : ℂ → ComplexFibre π q} {U : Set ℂ}

/-- The two interpretations of a disc in the projective ambient scheme. -/
theorem projective_curve (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π)
    (x : ℂ → ComplexFibre π q) :
    SchemePoint.map e ∘ (Subtype.val ∘ x) =
      SchemePoint.ofProjective ∘ (toProjective e he ∘ x) :=
  funext fun z => SchemePoint.ext (point_toProjective e he (x z)).symm

namespace HolomorphicOn

theorem mono (hx : HolomorphicOn x U) {V : Set ℂ} (h : V ⊆ U) : HolomorphicOn x V :=
  ⟨hx.1.mono h, fun W r z hz => hx.2 W r z (h hz)⟩

theorem holomorphicAt (hx : HolomorphicOn x U) {z : ℂ} (hz : z ∈ U) :
    SchemePoint.HolomorphicAt (Subtype.val ∘ x) z :=
  fun V r => hx.2 V r z hz

/-- For every morphism to projective space over ℂ, the normalized
representative is holomorphic at each parameter in the chosen chart. -/
theorem differentiableAt_lift (hx : HolomorphicOn x U) (ho : IsOpen U)
    (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π)
    {z : ℂ} (hz : z ∈ U) {i : Fin d} (hi : toProjective e he (x z) ∈ patch i) :
    DifferentiableAt ℂ (fun w => lift i (toProjective e he (x w))) z := by
  have hd := (hx.holomorphicAt hz).map e
  rw [projective_curve e he] at hd
  have hc := (continuous_toProjective e he).comp_continuousOn hx.1
  exact hd.differentiableAt_lift (hc.continuousAt (ho.mem_nhds hz)) hi

/-- On a whole disc in one standard chart, the normalized vector is
a holomorphic lift of the projective image. -/
theorem differentiableOn_lift (hx : HolomorphicOn x U) (ho : IsOpen U)
    (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π)
    {i : Fin d} (hi : ∀ z ∈ U, toProjective e he (x z) ∈ patch i) :
    DifferentiableOn ℂ (fun z => lift i (toProjective e he (x z))) U :=
  fun z hz => (hx.differentiableAt_lift ho e he hz (hi z hz)).differentiableWithinAt

/-- For a projective preimmersion it suffices to check one chart at
each parameter. The index may vary with the parameter. -/
theorem of_local_lifts (ho : IsOpen U) (e : Z ⟶ Space ℂ d) [IsPreimmersion e]
    (he : e ≫ projection ℂ d = complexBase π)
    (hc : ContinuousOn (toProjective e he ∘ x) U)
    (hd : ∀ z ∈ U, ∃ i, toProjective e he (x z) ∈ patch i ∧
      DifferentiableAt ℂ (fun w => lift i (toProjective e he (x w))) z) :
    HolomorphicOn x U := by
  have hx := (isEmbedding_toProjective e he).isInducing.continuousOn_iff.mpr hc
  refine ⟨hx, fun V r z hz hv => ?_⟩
  obtain ⟨i, hi, h⟩ := hd z hz
  have ha : SchemePoint.HolomorphicAt (Subtype.val ∘ x) z := by
    refine SchemePoint.HolomorphicAt.of_map e
      ((continuous_subtypeVal.comp_continuousOn hx).continuousAt (ho.mem_nhds hz)) ?_
    rw [projective_curve e he]
    exact SchemePoint.HolomorphicAt.of_projective (hc.continuousAt (ho.mem_nhds hz)) hi h
  exact ha V r hv

/-- A nonvanishing holomorphic vector of homogeneous coordinates
defines an intrinsic holomorphic disc. The vector can be unnormalized. -/
theorem of_projective (ho : IsOpen U) (e : Z ⟶ Space ℂ d) [IsPreimmersion e]
    (he : e ≫ projection ℂ d = complexBase π)
    {v : ℂ → Vec d} (hv : DifferentiableOn ℂ v U)
    (hvx : ∀ z ∈ U, ∃ h : v z ≠ 0,
      Projectivization.mk ℂ (v z) h = toProjective e he (x z)) :
    HolomorphicOn x U := by
  let P := toProjective e he ∘ x
  have hc : ContinuousOn P U := by
    let hn (z : U) : v z ≠ 0 := (hvx z z.property).choose
    have heq : U.domRestrict P = fun z : U => Projectivization.mk ℂ (v z) (hn z) :=
      funext fun z => (hvx z z.property).choose_spec.symm
    rw [continuousOn_iff_continuous_domRestrict, heq]
    exact Projectivization.continuous_mk
      (continuousOn_iff_continuous_domRestrict.mp hv.continuousOn) hn
  refine of_local_lifts ho e he hc fun z hz => ?_
  obtain ⟨i, hi⟩ := Projective.cover (P z)
  obtain ⟨hn, heq⟩ := hvx z hz
  have hni : v z i ≠ 0 := (mk_mem_patch_iff i (v z) hn).mp (by rw [heq]; exact hi)
  have hd := hv.differentiableAt (ho.mem_nhds hz)
  refine ⟨i, hi, (((differentiableAt_pi.mp hd i).inv hni).smul hd).congr_of_eventuallyEq ?_⟩
  filter_upwards [ho.eventually_mem hz] with w hw
  obtain ⟨hnw, hw'⟩ := hvx w hw
  change lift i (toProjective e he (x w)) = (v w i)⁻¹ • v w
  rw [← hw', lift_mk]

end HolomorphicOn

/-- On a fixed standard chart, the intrinsic and normalized coordinate
tests on the original fibre are equivalent. -/
theorem holomorphicOn_iff_differentiableOn_lift (ho : IsOpen U)
    (e : Z ⟶ Space ℂ d) [IsPreimmersion e] (he : e ≫ projection ℂ d = complexBase π)
    {i : Fin d} (hi : ∀ z ∈ U, toProjective e he (x z) ∈ patch i) :
    HolomorphicOn x U ↔ DifferentiableOn ℂ (fun z => lift i (toProjective e he (x z))) U :=
  ⟨fun hx => hx.differentiableOn_lift ho e he hi,
    fun hv => .of_projective ho e he hv fun z hz => ⟨lift_ne_zero (hi z hz), mk_lift (hi z hz)⟩⟩

end UniformSkoda.Punctured.ComplexFibre
