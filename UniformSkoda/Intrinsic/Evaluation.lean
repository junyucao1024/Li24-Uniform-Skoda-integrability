module

public import UniformSkoda.Intrinsic.ParamData
public import UniformSkoda.Proj.GlobalFormSections
public import UniformSkoda.Forms.PointPullback
public import UniformSkoda.Forms.AlgebraPullback

/-!
# Evaluation of a global form on an intrinsic analytic chart

Compute the frame of derivations by differentiating all local regular
functions. The restriction law for the algebraic form makes the
coefficient independent of the affine neighbourhood of the point.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter Topology
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction

namespace UniformSkoda.Punctured.SchemePoint
attribute [local instance] affineSectionAlgebra

variable {X : Scheme.{0}} {σ : X ⟶ ground} {n a b : ℕ}
    (η : GlobalGenerator σ n) (x : Ambient a b → SchemePoint X)
    (w : Ambient a b) (v : Fin n → Ambient a b)

/-- Algebraic evaluation in one affine neighbourhood, including the
values of all functions and their directional derivatives there. -/
@[expose] def EvaluatesIn (U : X.affineOpens) (c : ℂ) : Prop :=
  ∃ (y : ComplexPoint (AffineSections σ U)) (D : Fin n → TangentDerivation y),
    (∀ f, y f = value f (x w)) ∧
    (∀ f j, D j f = fderiv ℂ (fun z => value f (x z)) w (v j)) ∧
    evalDifferential y D (η.form U) = c

/-- Evaluation of the absolute differential in intrinsic coordinates.
The test quantifies over every affine open containing the point. -/
@[expose] def Evaluates (c : ℂ) : Prop :=
  ∀ U : X.affineOpens, (x w).base ∈ U.val → EvaluatesIn η x w v U c

variable {η x w v} {r : Ambient a b → ℂ} {U V : X.affineOpens} {c c' : ℂ}

private theorem exists_point (σ : X ⟶ ground) (U : X.affineOpens) {z : SchemePoint X}
    (hσ : z.hom ≫ σ = 𝟙 _) (hz : z.base ∈ U.val) :
    ∃ y : ComplexPoint (AffineSections σ U), ∀ f, y f = value f z := by
  have h : affineScalars σ U ≫ CommRingCat.ofHom (z.evalAt hz) = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, spec_affineScalars, ← Category.assoc,
      spec_evalAt z hz U.property, hσ, Spec.map_id]
  let y : ComplexPoint (AffineSections σ U) :=
    { __ := z.evalAt hz
      commutes' := fun c => ConcreteCategory.congr_hom h c }
  exact ⟨y, fun f => (value_of_mem hz f).symm⟩

theorem ParamAt.exists_evaluatesIn (h : ParamAt r x w)
    (hσ : ∀ᶠ z in 𝓝 w, (x z).hom ≫ σ = 𝟙 _) (hU : (x w).base ∈ U.val)
    (η : GlobalGenerator σ n) (v : Fin n → Ambient a b) :
    ∃ c, EvaluatesIn η x w v U c := by
  classical
  have hp : ∀ᶠ z in 𝓝 w, ∃ y : ComplexPoint (AffineSections σ U),
      ∀ f, y f = value f (x z) := by
    filter_upwards [hσ, h.continuousAt.eventually ((isOpen_locus U.val).eventually_mem hU)]
      with z hz hzu
    exact exists_point σ U hz hzu
  obtain ⟨y₀, _⟩ := hp.self_of_nhds
  obtain ⟨W, hw, ho, hm⟩ := eventually_nhds_iff.mp hp
  let y (z : Ambient a b) := if hz : z ∈ W then (hw z hz).choose else y₀
  have hy (f : AffineSections σ U) : (fun z => y z f) =ᶠ[𝓝 w] fun z => value f (x z) := by
    filter_upwards [ho.eventually_mem hm] with z hz
    rw [show y z = _ from dite_eq_left hz]
    exact (hw z hz).choose_spec f
  have hd (f : AffineSections σ U) : DifferentiableAt ℂ (fun z => y z f) w :=
    (h.analyticAt_value f hU).differentiableAt.congr_of_eventuallyEq (hy f)
  let D := fun j => pointDerivative y hd (v j)
  refine ⟨_, y w, D, fun f => (hy f).self_of_nhds, ?_, rfl⟩
  intro f j
  rw [← (hy f).fderiv_eq]
  exact pointDerivative_apply _ _ _ _

theorem EvaluatesIn.restrict_eq (h : EvaluatesIn η x w v U c)
    (h' : EvaluatesIn η x w v V c') (hx : ContinuousAt x w)
    (hVU : V ≤ U) (hw : (x w).base ∈ V.val) : c = c' := by
  obtain ⟨y, D, hy, hd, rfl⟩ := h
  obtain ⟨z, F, hz, hf, rfl⟩ := h'
  have he (f : AffineSections σ U) :
      (fun t => value (affineRestriction σ hVU f) (x t)) =ᶠ[𝓝 w] fun t => value f (x t) := by
    filter_upwards [hx.eventually ((isOpen_locus V.val).eventually_mem hw)] with t ht
    exact value_restrict (homOfLE (show V.val ≤ U.val from hVU)) f ht
  rw [← η.restrict_form hVU]
  apply evalDifferential_pullForm_of_eq _ _ _ _ _
  · intro f
    rw [hy, hz]
    exact (he f).self_of_nhds.symm
  · intro j f
    rw [hd, hf, (he f).fderiv_eq]

theorem EvaluatesIn.evaluates (hU : (x w).base ∈ U.val)
    (h : EvaluatesIn η x w v U c) (hp : ParamAt r x w)
    (hσ : ∀ᶠ z in 𝓝 w, (x z).hom ≫ σ = 𝟙 _) : Evaluates η x w v c := by
  intro V hV
  have hw : (x w).base ∈ U.val ⊓ V.val := ⟨hU, hV⟩
  obtain ⟨_, ⟨W, ha, rfl⟩, hz, hle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hw (U.val ⊓ V.val).isOpen
  let T : X.affineOpens := ⟨W, ha⟩
  obtain ⟨c₁, h₁⟩ := hp.exists_evaluatesIn hσ (U := T) hz η v
  obtain ⟨c₂, h₂⟩ := hp.exists_evaluatesIn hσ hV η v
  have e₁ := h.restrict_eq h₁ hp.continuousAt (fun _ ht => (hle ht).1) hz
  have e₂ := h₂.restrict_eq h₁ hp.continuousAt (fun _ ht => (hle ht).2) hz
  rwa [e₁, ← e₂]

/-- The intrinsic chart has a unique coefficient, even at a point
where the form could vanish. No rank premise is needed here. -/
theorem ParamAt.existsUnique_evaluates (h : ParamAt r x w)
    (hσ : ∀ᶠ z in 𝓝 w, (x z).hom ≫ σ = 𝟙 _) (η : GlobalGenerator σ n)
    (v : Fin n → Ambient a b) : ∃! c, Evaluates η x w v c := by
  obtain ⟨_, ⟨W, ha, rfl⟩, hz, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (mem_univ (x w).base) isOpen_univ
  let U : X.affineOpens := ⟨W, ha⟩
  obtain ⟨c, hc⟩ := h.exists_evaluatesIn hσ (U := U) hz η v
  exact ⟨c, hc.evaluates hz h hσ, fun _ h' =>
    (h' U hz).restrict_eq hc h.continuousAt le_rfl hz⟩

end UniformSkoda.Punctured.SchemePoint
