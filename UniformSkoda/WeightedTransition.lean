module

public import UniformSkoda.WeightedBasePartial
public import UniformSkoda.WeightedTransitionLinear

/-!
# Changing fibre coordinates for a relative form

Li, (1)–(2), §3.1. On a smooth fibre the pullback of an ambient form
is divided by the first partial derivative of the base. We prove the
transition law for this quotient from the ambient transition, including
the real Jacobian needed for the measure. All identities are local and
only differentiability at the point in question is used.
-/

public section

noncomputable section

open Filter Topology

namespace UniformSkoda

variable {p q p' q' n : ℕ} {Y : Type*}
    {t : Y → ℂ} {s : ℂ} {f : Ambient p' q' → Y}
    {ϕ : Ambient p q → Ambient p' q'} {σ : LogSpace p q → Ambient p q}
    {ψ : LogSpace p q → LogSpace p' q'} {z : LogSpace p q}

/-- The transition on the independent coordinates is differentiable
after identifying both sets of coordinates with the same vector space. -/
theorem differentiableAt_flatten_transition (h : p + q = n) (h' : p' + q' = n)
    (hϕ : DifferentiableAt ℂ ϕ (σ z)) (hσ : DifferentiableAt ℂ σ z)
    (hψ : independentProjection ∘ ϕ ∘ σ =ᶠ[𝓝 z] ψ) :
    DifferentiableAt ℂ (flatten h' ∘ ψ ∘ (flatten h).symm) (flatten h z) := by
  have dψ : DifferentiableAt ℂ ψ z :=
    ((independentProjectionCLM p' q').differentiableAt.comp z
      (hϕ.comp z hσ)).congr_of_eventuallyEq hψ.symm
  exact (flatten h').differentiableAt.comp _
    (DifferentiableAt.comp _ (by simpa using dψ) (flatten h).symm.differentiableAt)

/-- The full complex Jacobian times the target partial derivative equals
the source partial derivative times the independent complex Jacobian.
No choice of the target graph away from the overlap is required. -/
theorem det_graph_transition (h : p + q = n) (h' : p' + q' = n)
    (ht : DifferentiableAt ℂ (t ∘ f) (ϕ (σ z)))
    (hϕ : DifferentiableAt ℂ ϕ (σ z)) (hσ : DifferentiableAt ℂ σ z)
    (hproj : independentProjection ∘ σ =ᶠ[𝓝 z] id)
    (hψ : independentProjection ∘ ϕ ∘ σ =ᶠ[𝓝 z] ψ)
    (hs : t ∘ f ∘ ϕ ∘ σ =ᶠ[𝓝 z] fun _ => s) :
    (LinearMap.toMatrix (ambientBasis (congrArg (· + 1) h))
      (ambientBasis (congrArg (· + 1) h')) (fderiv ℂ ϕ (σ z)).toLinearMap).det *
      basePartial t f (ϕ (σ z)) =
    basePartial t (f ∘ ϕ) (σ z) *
      (fderiv ℂ (flatten h' ∘ ψ ∘ (flatten h).symm) (flatten h z)).det := by
  have dϕσ := hϕ.hasFDerivAt.comp z hσ.hasFDerivAt
  have dσ := ((independentProjectionCLM p q).hasFDerivAt.comp z
    hσ.hasFDerivAt).congr_of_eventuallyEq hproj.symm
  have dT := (ht.hasFDerivAt.comp z dϕσ).congr_of_eventuallyEq hs.symm
  have dψ := ((independentProjectionCLM p' q').hasFDerivAt.comp z
    dϕσ).congr_of_eventuallyEq hψ.symm
  have dJ := (flatten h').hasFDerivAt.comp z dψ
  rw [basePartial_eq_fderiv ht, basePartial_eq_fderiv (t := t) (f := f ∘ ϕ) (ht.comp _ hϕ),
    ← Function.comp_assoc t f ϕ, fderiv_comp _ ht hϕ]
  apply det_graph_linear h h' (fderiv ℂ (t ∘ f) (ϕ (σ z))).toLinearMap
    (fderiv ℂ ϕ (σ z)).toLinearMap (fderiv ℂ σ z).toLinearMap
    (fderiv ℂ (flatten h' ∘ ψ ∘ (flatten h).symm) (flatten h z)).toLinearMap
  · exact fun v => DFunLike.congr_fun (dσ.unique (hasFDerivAt_id z)) v
  · exact fun v => DFunLike.congr_fun (dT.unique (hasFDerivAt_const s z)) v
  · intro v
    rw [← Function.comp_assoc, fderiv_comp _ (by simpa using dJ.differentiableAt)
      (flatten h).symm.differentiableAt, ContinuousLinearEquiv.symm_apply_apply, dJ.fderiv,
      (flatten h).symm.hasFDerivAt.fderiv]
    rfl

variable {e : Ambient p q → Y}

/-- The density equality needed to glue chart measures. The ambient
coefficients `u` and `v` can come from different formulas for the form. -/
theorem normSq_graph_transition (h : p + q = n) (h' : p' + q' = n)
    (ht : DifferentiableAt ℂ (t ∘ f) (ϕ (σ z)))
    (hϕ : DifferentiableAt ℂ ϕ (σ z)) (hσ : DifferentiableAt ℂ σ z)
    (hproj : independentProjection ∘ σ =ᶠ[𝓝 z] id)
    (hψ : independentProjection ∘ ϕ ∘ σ =ᶠ[𝓝 z] ψ)
    (hs : t ∘ e ∘ σ =ᶠ[𝓝 z] fun _ => s)
    (he : e =ᶠ[𝓝 (σ z)] f ∘ ϕ)
    (he' : basePartial t e (σ z) ≠ 0) (hf' : basePartial t f (ϕ (σ z)) ≠ 0)
    {u v : ℂ} (huv : u = v * (LinearMap.toMatrix (ambientBasis (congrArg (· + 1) h))
      (ambientBasis (congrArg (· + 1) h')) (fderiv ℂ ϕ (σ z)).toLinearMap).det) :
    ‖u / basePartial t e (σ z)‖ ^ 2 = ‖v / basePartial t f (ϕ (σ z))‖ ^ 2 *
      |(fderiv ℝ (flatten h' ∘ ψ ∘ (flatten h).symm) (flatten h z)).det| := by
  have hs' : t ∘ f ∘ ϕ ∘ σ =ᶠ[𝓝 z] fun _ => s :=
    ((he.comp_tendsto hσ.continuousAt).fun_comp t).symm.trans hs
  have hd := det_graph_transition h h' ht hϕ hσ hproj hψ hs'
  rw [← basePartial_congr (t := t) he] at hd
  have hq : u / basePartial t e (σ z) = v / basePartial t f (ϕ (σ z)) *
      (fderiv ℂ (flatten h' ∘ ψ ∘ (flatten h).symm) (flatten h z)).det := by
    rw [huv, div_mul_eq_mul_div, div_eq_div_iff he' hf', mul_assoc, hd]
    ring
  rw [hq, norm_mul, mul_pow,
    real_det_complex (differentiableAt_flatten_transition h h' hϕ hσ hψ),
    abs_of_nonneg (sq_nonneg _)]

/-- For a single patch of the ambient form the determinant identity on
coefficients follows directly by pulling back its wedges. -/
theorem FormPatch.normSq_graph_transition (P : FormPatch Y (n+1))
    (h : p + q = n) (h' : p' + q' = n)
    (ht : DifferentiableAt ℂ (t ∘ f) (ϕ (σ z)))
    (hϕ : DifferentiableAt ℂ ϕ (σ z)) (hσ : DifferentiableAt ℂ σ z)
    (hproj : independentProjection ∘ σ =ᶠ[𝓝 z] id)
    (hψ : independentProjection ∘ ϕ ∘ σ =ᶠ[𝓝 z] ψ)
    (hs : t ∘ e ∘ σ =ᶠ[𝓝 z] fun _ => s)
    (he : e =ᶠ[𝓝 (σ z)] f ∘ ϕ)
    (he' : basePartial t e (σ z) ≠ 0) (hf' : basePartial t f (ϕ (σ z)) ≠ 0)
    (hc : ∀ i, DifferentiableAt ℂ (P.coord i ∘ f) (ϕ (σ z))) :
    ‖P.coefficient t (congrArg (· + 1) h) e (σ z) / basePartial t e (σ z)‖ ^ 2 =
      ‖P.coefficient t (congrArg (· + 1) h') f (ϕ (σ z)) / basePartial t f (ϕ (σ z))‖ ^ 2 *
        |(fderiv ℝ (flatten h' ∘ ψ ∘ (flatten h).symm) (flatten h z)).det| := by
  apply UniformSkoda.normSq_graph_transition h h' ht hϕ hσ hproj hψ hs he he' hf'
  rw [P.coefficient_congr t _ he, P.coefficient_comp_of_eq_dim t _ f _ hc hϕ]

end UniformSkoda
