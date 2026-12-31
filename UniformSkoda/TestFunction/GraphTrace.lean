module

public import UniformSkoda.TestFunction.FrameTrace
public import UniformSkoda.TestFunction.Tangent
public import UniformSkoda.WeightedBasePartial
public import UniformSkoda.IndependentDomain

/-!
# The Levi trace on a nonzero product fibre

Li §2.1, Lemma 2.1. The graph solving the product equation identifies
the independent variables with the fibre. Its differential identifies
their tangent space with the kernel of the differential of the product.
This transfers the trace in an ambient frame to the ordinary Levi trace
of the restriction in holomorphic coordinates. It only depends on the
germ on the fibre.
-/

public section
noncomputable section

open Set Filter
open scoped Topology

namespace UniformSkoda.TestFunction

variable {p q n : ℕ} {z : Ambient p q} {a t : ℂ}

theorem analyticAt_independentProjection (z : Ambient p q) :
    AnalyticAt ℂ independentProjection z :=
  (independentProjectionCLM p q).analyticAt z

theorem independentProjection_cartesianFibre (s : ℂ) (w : LogSpace p q) :
    independentProjection (cartesianFibre s w) = w := rfl

theorem productMap_graph (ha : a ≠ 0) (t : ℂ) {w : LogSpace p q} (hw : ∀ j, w.1 j ≠ 0) :
    productMap a (cartesianFibre (t / a) w) = t := by
  rw [productMap, prod_cartesianFibre _ hw, mul_div_cancel₀ _ ha]

theorem cartesianFibre_independentProjection (hz : productMap a z = t) (ht : t ≠ 0) :
    cartesianFibre (t / a) (independentProjection z) = z := by
  have hn := hz.trans_ne ht
  have ha : a ≠ 0 := left_ne_zero_of_mul hn
  have hp : (∏ j, z.1 (some j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => factor_ne_zero hn (some j)
  refine Prod.ext (funext fun i => ?_) rfl
  cases i with
  | some _ => rfl
  | none =>
    change t / a / (∏ j, z.1 (some j)) = z.1 none
    rw [← hz, productMap, mul_div_cancel_left₀ _ ha, Fintype.prod_option,
      mul_div_cancel_right₀ _ hp]

/-- The nonzero fibre is a single graph on the complement of the
independent coordinate hyperplanes. -/
@[expose] def graphHomeomorph (p q : ℕ) (ha : a ≠ 0) (ht : t ≠ 0) :
    {w : LogSpace p q // ∀ j, w.1 j ≠ 0} ≃ₜ {z : Ambient p q // productMap a z = t} where
  toFun w := ⟨cartesianFibre (t / a) w.val, productMap_graph ha _ w.property⟩
  invFun z := ⟨independentProjection z.val, fun j =>
    factor_ne_zero (z.property.trans_ne ht) (some j)⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (cartesianFibre_independentProjection z.property ht)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_iff_continuousAt.mpr fun w => ?_
    exact (analyticAt_cartesianFibre _ w.property).continuousAt.comp
      continuous_subtypeVal.continuousAt
  continuous_invFun := by
    exact ((independentProjectionCLM p q).continuous.comp continuous_subtypeVal).subtype_mk _

theorem analyticAt_graph (hz : productMap a z = t) (ht : t ≠ 0) :
    AnalyticAt ℂ (cartesianFibre (t / a)) (independentProjection z) :=
  analyticAt_cartesianFibre _ fun j => factor_ne_zero (hz.trans_ne ht) (some j)

theorem graph_eventually (hz : productMap a z = t) (ht : t ≠ 0) :
    productMap a ∘ cartesianFibre (t / a) =ᶠ[𝓝 (independentProjection z)] fun _ => t := by
  have hn : ∀ᶠ w in 𝓝 (independentProjection z), ∀ j, w.1 j ≠ 0 :=
    eventually_all.mpr fun j =>
      ((continuous_apply j).comp continuous_fst).continuousAt.eventually_ne
        (factor_ne_zero (hz.trans_ne ht) (some j))
  exact hn.mono fun _ hw => productMap_graph (left_ne_zero_of_mul (hz.trans_ne ht)) _ hw

theorem tendsto_graph (hz : productMap a z = t) (ht : t ≠ 0) :
    Tendsto (cartesianFibre (t / a)) (𝓝 (independentProjection z))
      (𝓝[{y | productMap a y = t}] z) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, graph_eventually hz ht⟩
  exact (cartesianFibre_independentProjection hz ht) ▸ (analyticAt_graph hz ht).continuousAt.tendsto

theorem independentProjection_fderiv_graph (hz : productMap a z = t) (ht : t ≠ 0)
    (v : LogSpace p q) :
    independentProjection (fderiv ℂ (cartesianFibre (t / a)) (independentProjection z) v) = v := by
  let P := independentProjectionCLM p q
  have he : P ∘ cartesianFibre (t / a) = id := rfl
  have h := fderiv_comp (independentProjection z) P.differentiableAt
    (analyticAt_graph hz ht).differentiableAt
  rw [he, fderiv_id, ContinuousLinearMap.fderiv] at h
  exact congrArg (fun L => L v) h.symm

theorem fderiv_graph_mem (hz : productMap a z = t) (ht : t ≠ 0) (v : LogSpace p q) :
    fderiv ℂ (cartesianFibre (t / a)) (independentProjection z) v ∈ tangent a z := by
  have h := (graph_eventually hz ht).fderiv_eq (𝕜 := ℂ)
  have hd : DifferentiableAt ℂ (productMap a)
      (cartesianFibre (t / a) (independentProjection z)) := by
    unfold productMap
    fun_prop
  rw [fderiv_comp _ hd (analyticAt_graph hz ht).differentiableAt,
    cartesianFibre_independentProjection hz ht, fderiv_const_apply] at h
  exact congrArg (fun L => L v) h

theorem fderiv_graph_range (hz : productMap a z = t) (ht : t ≠ 0) :
    LinearMap.range (fderiv ℂ (cartesianFibre (t / a)) (independentProjection z)).toLinearMap =
      tangent a z := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact fderiv_graph_mem hz ht v
  · rw [LinearMap.finrank_range_of_inj, finrank_tangent (hz.trans_ne ht),
      Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin]
    exact Function.LeftInverse.injective (g := independentProjection)
      (independentProjection_fderiv_graph hz ht)

/-- Projection is inverse to the graph differential on the whole
tangent space, including the case of no independent divisorial variables. -/
theorem fderiv_graph_projection (hz : productMap a z = t) (ht : t ≠ 0)
    {v : Ambient p q} (hv : v ∈ tangent a z) :
    fderiv ℂ (cartesianFibre (t / a)) (independentProjection z) (independentProjection v) = v := by
  rw [← fderiv_graph_range hz ht] at hv
  obtain ⟨w, rfl⟩ := hv
  rw [ContinuousLinearMap.coe_coe, independentProjection_fderiv_graph hz ht]

/-- Independent variables identify complex-linearly with the fibre
tangent space. The inverse just deletes the dependent coordinate. -/
@[expose] def graphTangentEquiv (hz : productMap a z = t) (ht : t ≠ 0) :
    LogSpace p q ≃L[ℂ] tangent a z where
  toFun v := ⟨_, fderiv_graph_mem hz ht v⟩
  invFun v := independentProjection v.val
  left_inv := independentProjection_fderiv_graph hz ht
  right_inv v := Subtype.ext (fderiv_graph_projection hz ht v.property)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  continuous_toFun := Continuous.subtype_mk (ContinuousLinearMap.continuous _) _
  continuous_invFun := (independentProjectionCLM p q).continuous.comp continuous_subtypeVal

/-- The squared length on graph coordinates induced by the ambient
metric at the point in the fibre. -/
@[expose] def graphMetric (a t : ℂ) (z : Ambient p q) (G : Ambient p q → ℝ) :
    LogSpace p q → ℝ :=
  G ∘ fderiv ℂ (cartesianFibre (t / a)) (independentProjection z)

variable {G : Ambient p q → ℝ} {e : Fin n → Ambient p q} {f f' : Ambient p q → ℝ}

theorem IsHermitian.graph_metric (hG : IsHermitian G) (hz : productMap a z = t) (ht : t ≠ 0) :
    IsHermitian (graphMetric a t z G) := by
  obtain ⟨d, L, hi, hL⟩ := hG
  let D := fderiv ℂ (cartesianFibre (t / a)) (independentProjection z)
  have hinj : Function.Injective D := Function.LeftInverse.injective (g := independentProjection)
    (independentProjection_fderiv_graph hz ht)
  exact ⟨d, L.comp D.toLinearMap, hi.comp hinj, fun v => hL (D v)⟩

/-- Projection carries every ambient orthonormal tangent frame to a
full frame in independent variables for the induced Hermitian metric. -/
theorem IsFrame.graph_frame (he : IsFrame G (tangent a z) e)
    (hz : productMap a z = t) (ht : t ≠ 0) :
    IsFrame (graphMetric a t z G) ⊤ (fun j => independentProjection (e j)) := by
  refine ⟨fun _ => Submodule.mem_top, ?_, ?_⟩
  · intro v _
    obtain ⟨c, hc⟩ := he.span _ (fderiv_graph_mem hz ht v)
    refine ⟨c, ?_⟩
    simpa only [map_sum, map_smul, independentProjectionCLM_apply,
      independentProjection_fderiv_graph hz ht] using congrArg (independentProjectionCLM p q) hc
  · intro c
    simp only [graphMetric, Function.comp_apply, map_sum, map_smul,
      fun j => fderiv_graph_projection hz ht (he.mem j), he.norm_sq]

/-- Pull a trace back to an honest function on an open set of the
independent variables. The equality uses the holomorphic chain rule. -/
theorem IsFrame.graph_leviTrace (he : IsFrame G (tangent a z) e)
    (hz : productMap a z = t) (ht : t ≠ 0) (hf : ContDiffAt ℝ 2 f z) :
    leviTrace f z e = leviTrace (f ∘ cartesianFibre (t / a)) (independentProjection z)
      (fun j => independentProjection (e j)) := by
  have hd : ContDiffAt ℝ 2 f (cartesianFibre (t / a) (independentProjection z)) := by
    rwa [cartesianFibre_independentProjection hz ht]
  rw [leviTrace_comp hd (analyticAt_graph hz ht).contDiffAt,
    cartesianFibre_independentProjection hz ht]
  simp only [fun j => fderiv_graph_projection hz ht (he.mem j)]

/-- Only the germ of the restriction to the fibre matters. In particular
the ambient extensions need not agree in any ambient neighbourhood. -/
theorem IsFrame.leviTrace_eq_of_fibre (he : IsFrame G (tangent a z) e)
    (hz : productMap a z = t) (ht : t ≠ 0) (hf : ContDiffAt ℝ 2 f z)
    (hf' : ContDiffAt ℝ 2 f' z) (hfg : f =ᶠ[𝓝[{w | productMap a w = t}] z] f') :
    leviTrace f z e = leviTrace f' z e := by
  rw [he.graph_leviTrace hz ht hf, he.graph_leviTrace hz ht hf']
  exact leviTrace_congr (hfg.comp_tendsto (tendsto_graph hz ht)) _

/-- Independence of both the ambient extension and the orthonormal frame. -/
theorem IsFrame.leviTrace_eq_of_fibre_and_frame {m : ℕ} {e' : Fin m → Ambient p q}
    (he : IsFrame G (tangent a z) e) (he' : IsFrame G (tangent a z) e')
    (hz : productMap a z = t) (ht : t ≠ 0) (hf : ContDiffAt ℝ 2 f z)
    (hf' : ContDiffAt ℝ 2 f' z) (hfg : f =ᶠ[𝓝[{w | productMap a w = t}] z] f') :
    leviTrace f z e = leviTrace f' z e' :=
  (he.leviTrace_eq_of_fibre hz ht hf hf' hfg).trans (he.leviTrace_eq he' f' z)

/-- Coordinate expression of a function defined on the fibre itself.
The value outside the chart is irrelevant to all germs used below. -/
@[expose] def graphRestriction (a t : ℂ) (φ : {y : Ambient p q // productMap a y = t} → ℝ)
    (w : LogSpace p q) : ℝ :=
  if h : productMap a (cartesianFibre (t / a) w) = t then φ ⟨_, h⟩ else 0

variable {φ : {y : Ambient p q // productMap a y = t} → ℝ}

theorem graphRestriction_apply (hz : productMap a z = t) (ht : t ≠ 0) :
    graphRestriction a t φ (independentProjection z) = φ ⟨z, hz⟩ := by
  unfold graphRestriction
  simp only [cartesianFibre_independentProjection hz ht, dite_eq_left hz]

theorem graphRestriction_eventuallyEq (hz : productMap a z = t) (ht : t ≠ 0)
    (hφ : φ =ᶠ[𝓝 ⟨z, hz⟩] f ∘ Subtype.val) :
    graphRestriction a t φ =ᶠ[𝓝 (independentProjection z)] f ∘ cartesianFibre (t / a) := by
  have hc : ∀ᶠ v in 𝓝[{w | productMap a w = t}] z, ∀ h : productMap a v = t, φ ⟨v, h⟩ = f v := by
    apply (eventually_nhds_subtype_iff {w | productMap a w = t} ⟨z, hz⟩
      (fun v => ∀ h : productMap a v = t, φ ⟨v, h⟩ = f v)).mp
    exact hφ.mono fun _ hv _ => hv
  filter_upwards [(tendsto_graph hz ht).eventually hc, graph_eventually hz ht] with v hv he
  exact (dite_eq_left he).trans (hv he)

theorem contDiffAt_graphRestriction (hz : productMap a z = t) (ht : t ≠ 0)
    (hf : ContDiffAt ℝ 2 f z) (hφ : φ =ᶠ[𝓝 ⟨z, hz⟩] f ∘ Subtype.val) :
    ContDiffAt ℝ 2 (graphRestriction a t φ) (independentProjection z) := by
  have hd : ContDiffAt ℝ 2 f (cartesianFibre (t / a) (independentProjection z)) := by
    rwa [cartesianFibre_independentProjection hz ht]
  have hg : ContDiffAt ℂ 2 (cartesianFibre (t / a)) (independentProjection z) :=
    (analyticAt_graph hz ht).contDiffAt
  exact (hd.comp _ (hg.restrict_scalars ℝ)).congr_of_eventuallyEq
    (graphRestriction_eventuallyEq hz ht hφ)

/-- Compare the ambient computation with the intrinsic trace of a function
on the fibre, using any frame for the induced metric in graph coordinates. -/
theorem IsFrame.leviTrace_eq_graphRestriction {m : ℕ} {e' : Fin m → LogSpace p q}
    (he : IsFrame G (tangent a z) e) (he' : IsFrame (graphMetric a t z G) ⊤ e')
    (hz : productMap a z = t) (ht : t ≠ 0) (hf : ContDiffAt ℝ 2 f z)
    (hφ : φ =ᶠ[𝓝 ⟨z, hz⟩] f ∘ Subtype.val) :
    leviTrace f z e = leviTrace (graphRestriction a t φ) (independentProjection z) e' := by
  rw [he.graph_leviTrace hz ht hf, (he.graph_frame hz ht).leviTrace_eq he']
  exact leviTrace_congr (graphRestriction_eventuallyEq hz ht hφ).symm _

/-- In the nonzero chart a twice differentiable function on the fibre
extends by projection, even if no extension was given. -/
theorem contDiffAt_graphRestriction_iff (hz : productMap a z = t) (ht : t ≠ 0) :
    ContDiffAt ℝ 2 (graphRestriction a t φ) (independentProjection z) ↔
      ∃ F : Ambient p q → ℝ, ContDiffAt ℝ 2 F z ∧ φ =ᶠ[𝓝 ⟨z, hz⟩] F ∘ Subtype.val := by
  constructor
  · intro hd
    have hp : ContDiffAt ℂ 2 independentProjection z :=
      (analyticAt_independentProjection z).contDiffAt
    exact ⟨_, hd.comp z (hp.restrict_scalars ℝ),
      Eventually.of_forall fun v => (graphRestriction_apply v.property ht).symm⟩
  · rintro ⟨F, hd, he⟩
    exact contDiffAt_graphRestriction hz ht hd he

/-- The real squared gradient on a fibre is also computed in the
independent coordinates. Only differentiability is needed here. -/
theorem IsFrame.graph_frameEnergy (he : IsFrame G (tangent a z) e)
    (hz : productMap a z = t) (ht : t ≠ 0) (hf : DifferentiableAt ℝ f z) :
    frameEnergy f z e = frameEnergy (f ∘ cartesianFibre (t / a)) (independentProjection z)
      (fun j => independentProjection (e j)) := by
  have hd : DifferentiableAt ℝ f (cartesianFibre (t / a) (independentProjection z)) := by
    rwa [cartesianFibre_independentProjection hz ht]
  have hg := (analyticAt_graph hz ht).differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hc := (hd.hasFDerivAt.comp _ hg).fderiv
  rw [cartesianFibre_independentProjection hz ht] at hc
  simp only [frameEnergy, energy, hc, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', map_smul,
    fun j => fderiv_graph_projection hz ht (he.mem j)]

theorem IsFrame.frameEnergy_eq_graphRestriction {m : ℕ} {e' : Fin m → LogSpace p q}
    (he : IsFrame G (tangent a z) e) (he' : IsFrame (graphMetric a t z G) ⊤ e')
    (hz : productMap a z = t) (ht : t ≠ 0) (hf : DifferentiableAt ℝ f z)
    (hφ : φ =ᶠ[𝓝 ⟨z, hz⟩] f ∘ Subtype.val) :
    frameEnergy f z e = frameEnergy (graphRestriction a t φ) (independentProjection z) e' := by
  rw [he.graph_frameEnergy hz ht hf, (he.graph_frame hz ht).frameEnergy_eq he']
  simp only [frameEnergy, energy, (graphRestriction_eventuallyEq hz ht hφ).fderiv_eq (𝕜 := ℝ)]

end UniformSkoda.TestFunction
