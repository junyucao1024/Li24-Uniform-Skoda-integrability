module

public import UniformSkoda.MongeAmpere.Equivalence
public import UniformSkoda.MongeAmpere.Intrinsic
public import UniformSkoda.Fixed.Frame

/-!
# The singular test classes on the original fibre agree

A straight line in a compatible chart pulls regular functions back to
holomorphic functions. Conversely, such intrinsic curves have analytic
coordinate functions on the manifold. Hence the local ω-psh tests and
the disc criterion from the algebraic formulation of (1) coincide.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme
open UniformSkoda.Punctured UniformSkoda.Punctured.ComplexFibre
open PshLines

namespace UniformSkoda.Punctured.ComplexFibre

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {d n m : ℕ} {t : ℂ}
    {e : Z ⟶ Space ℂ d} {he : e ≫ projection ℂ d = complexBase π}
    [ChartedSpace (MongeAmpere.Space n) (ComplexFibre π q)]
    [IsManifold 𝓘(ℂ, MongeAmpere.Space n) ω (ComplexFibre π q)]
    {Ω : KahlerForm n (ComplexFibre π q)}
    {u : ComplexFibre π q → EReal}

open MongeAmpere

local notation "j" => toProjective (q := q) e he
local notation "χ" => chartAt (MongeAmpere.Space n)

variable [IsPreimmersion e]

omit [IsManifold 𝓘(ℂ, MongeAmpere.Space n) ω (ComplexFibre π q)] in
theorem Normalized.in_chart (hu : Normalized e he m t u)
    (hj : Compatible n j) (x : ComplexFibre π q) (i : Fin d) :
    PlurisubharmonicOn (fun z => u ((χ x).symm z) + (weight j m t i ((χ x).symm z) : EReal))
      (χ x '' ((χ x).source ∩ j ⁻¹' patch i)) := by
  let V := (χ x).source ∩ j ⁻¹' patch i
  have ho : IsOpen V := (χ x).open_source.inter ((open_patch i).preimage hj.1)
  have hs : V ⊆ (χ x).source := inter_subset_left
  have ht : χ x '' V ⊆ (χ x).target := ((χ x).mapsTo.mono_left hs).image_subset
  have hi (z) (hz : z ∈ χ x '' V) : j ((χ x).symm z) ∈ patch i := by
    obtain ⟨y, hy, rfl⟩ := hz
    rw [(χ x).left_inv (hs hy)]
    exact hy.2
  have ha (z) (hz : z ∈ χ x '' V) : AnalyticAt ℂ (lift i ∘ j ∘ (χ x).symm) z :=
    (hj.2 x).analytic_lift hj.1 (ht hz) i (hi z hz)
  have hw := (χ x).isOpen_image_of_subset_source ho hs
  apply psh_of_circleSubmeanOn_lines hw
  · intro z _
    exact ((add_le_add_left (hu.nonpos _) _).trans_lt (by simp [EReal.coe_lt_top])).ne
  · have hc : ContinuousOn (weight j m t i ∘ (χ x).symm) (χ x '' V) := fun z hz =>
      ((hj.2 x).smooth hj.1 (ht hz) (hi _ hz) m t).continuousAt.continuousWithinAt
    exact upperSemicontinuousOn_add_coe ((hu.1.upperSemicontinuousOn univ).comp
      ((χ x).symm.continuousOn.mono ht) (mapsTo_univ _ _)) hc
  · intro a b
    let L := fun z : ℂ => a + z • b
    have hl : Differentiable ℂ L := by unfold L; fun_prop
    have hU := hw.preimage hl.continuous
    have hP (z) (hz : z ∈ L ⁻¹' (χ x '' V)) : j (((χ x).symm ∘ L) z) ∈ patch i := hi _ hz
    have hhol : HolomorphicOn ((χ x).symm ∘ L) (L ⁻¹' (χ x '' V)) :=
      (holomorphicOn_iff_differentiableOn_lift hU e he hP).mpr
        fun z hz => ((ha _ hz).differentiableAt.comp z (hl z)).differentiableWithinAt
    exact hu.2.2 _ hU _ hhol i hP

variable [T2Space (ComplexFibre π q)] [CompactSpace (ComplexFibre π q)]

theorem normalized_iff_normalizedPsh (hj : Compatible n j) (hΩ : IsFS j m t Ω) :
    Normalized e he m t u ↔ NormalizedPsh Ω u := by
  constructor
  · intro hu
    refine ⟨hu.2.1, fun x => ?_⟩
    obtain ⟨i, hi⟩ := Projective.cover (j x)
    let V := (χ x).source ∩ j ⁻¹' patch i
    have ho : IsOpen V := (χ x).open_source.inter ((open_patch i).preimage hj.1)
    have hx : x ∈ V := ⟨mem_chart_source _ _, hi⟩
    exact ⟨V, _, hx, hΩ.localMetric hj ho inter_subset_left (i := i) (fun _ hy => hy.2),
      hu.in_chart hj x i _ (mem_image_of_mem _ hx)⟩
  · intro hu
    refine ⟨hu.upperSemicontinuous, hu.1, ?_⟩
    intro U hU g hg i hi
    apply circleSubmeanOn_of_psh
    intro z hz
    let x := g z
    let V := (χ x).source ∩ j ⁻¹' patch i
    have ho : IsOpen V := (χ x).open_source.inter ((open_patch i).preimage hj.1)
    have hx : g z ∈ V := ⟨mem_chart_source _ _, hi z hz⟩
    have hm : LocalMetric Ω x V (weight j m t i) :=
      hΩ.localMetric hj ho inter_subset_left (fun _ hy => hy.2)
    have hp := hu.in_chart hm _ (mem_image_of_mem _ hx)
    have hc := hg.1.continuousAt (hU.mem_nhds hz)
    have ha := (hg.differentiableOn_lift hU e he hi).analyticOnNhd hU z hz
    have he' : AnalyticAt ℂ (χ x ∘ g) z :=
      (hj.2 x).coordinates hc hx.1 fun _ hk =>
        analyticAt_change_lift (hj.1.continuousAt.comp hc) (hi z hz) ha hk
    apply (pshAt_comp (f := χ x ∘ g) hp he').congr
    filter_upwards [hc.eventually ((χ x).eventually_left_inverse hx.1)] with w hw
    simp only [Function.comp_apply, hw, weight]

theorem normalized_iff_local (hj : Compatible n j) (hΩ : IsFS j m t Ω)
    {U : ComplexFibre π q → Set (ComplexFibre π q)}
    {P : ComplexFibre π q → ComplexFibre π q → ℝ}
    (hx : ∀ x, x ∈ U x) (hp : ∀ x, LocalMetric Ω x (U x) (P x)) :
    Normalized e he m t u ↔ Psh n U P u :=
  (normalized_iff_normalizedPsh hj hΩ).trans (normalizedPsh_iff hx hp)

end UniformSkoda.Punctured.ComplexFibre
