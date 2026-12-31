module

public import UniformSkoda.Reduction.Principal
public import Hironaka.Manifold.Snc.Coherence
public import Hironaka.Manifold.BlowUp.Transform.Colon
public import Hironaka.Manifold.Submanifold.Ideal
public import Hironaka.Manifold.Snc.Basic
public import Hironaka.Manifold.Sheaf.LocalRing
public import Hironaka.Manifold.IdealSheaf.Pullback
public import Hironaka.Manifold.Germ.StalkMap
import Mathlib.Tactic

/-!
# From a stalk ideal to an analytic unit on a neighbourhood

Use the same generator at every point. The resulting factorization of
the parameter is an identity of functions near the chosen point, hence
an identity of ideals at all sufficiently close points.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Principal

open Manifold IsManifold TopologicalSpace
open scoped Manifold ContDiff

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : AnalyticManifold.{u} ℂ E} {n : ℕ} {π : X → ℂ}
  {J : AnalyticManifold.IdealSheaf X}

abbrev Stalk (X : AnalyticManifold.{u} ℂ E) (x : X) :=
  AnalyticManifold.IdealSheaf.stalkRing X x

/-- The principal ideal with specified analytic generator. -/
@[expose] def Generated (J : AnalyticManifold.IdealSheaf X) (π : X → ℂ) : Prop :=
  ∀ x : X, ∃ a : Stalk X x, J.stalkIdeal x = Ideal.span {a} ∧
    stalkToGerm 𝓘(ℂ,E) ω X x a = (π : (𝓝 x).Germ ℂ)

theorem Generated.pullback {Y : AnalyticManifold.{u} ℂ E}
    (h : Generated J π) (p : AnalyticMap Y X) :
    Generated (J.pullback p p.contMDiff) (π ∘ p) := by
  intro y
  obtain ⟨s,hs,hg⟩ := h (p y)
  refine ⟨germMap p p.contMDiff y s,?_,?_⟩
  · rw [IdealSheaf.stalkIdeal_pullback,hs,Ideal.map_span,image_singleton]
  · rw [stalkToGerm_germMap,hg,Germ.coe_compTendsto]

theorem unit_iff {x : X} {a : Stalk X x} {u : X → ℂ}
    (hu : stalkToGerm 𝓘(ℂ,E) ω X x a = (u : (𝓝 x).Germ ℂ)) :
    IsUnit a ↔ u x ≠ 0 := by
  rw [contMDiffSheafCommRing.isUnit_stalk_iff]
  change eval ℂ E X x a ≠ 0 ↔ _
  rw [eval_eq_value,hu,Germ.value_ofFun]

/-- A product section and the germ represented by its coordinate
expression. The product can run over just the branches at a point. -/
theorem coord_germ {ι : Type*} [Fintype ι] (ψ : E ≃L[ℂ] (Fin n → ℂ))
    {e : OpenPartialHomeomorph X E} (he : e ∈ maximalAtlas 𝓘(ℂ,E) ω X)
    {x : X} (hx : x ∈ e.source) (c : ι → Fin n) (a : ι → ℕ) :
    stalkToGerm 𝓘(ℂ,E) ω X x (∏ i, coord E ψ e he hx (c i) ^ a i) =
      ((fun y : X => ∏ i, ψ (e y) (c i) ^ a i) : (𝓝 x).Germ ℂ) := by
  have hd (i) : stalkToGerm 𝓘(ℂ,E) ω X x (coord E ψ e he hx (c i)) =
      (Germ.coeRingHom (𝓝 x)) (fun y => ψ (e y) (c i)) := by
    rw [stalkToGerm_coord]
    apply Germ.coe_eq.mpr
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [extendSection_of_mem ℂ E _ hy]
    rfl
  have hp : (fun y : X => ∏ i, ψ (e y) (c i) ^ a i) =
      (∏ i, (fun y : X => ψ (e y) (c i)) ^ a i) := by
    funext y
    simp only [Finset.prod_apply,Pi.pow_apply]
  rw [hp]
  change _ = Germ.coeRingHom (𝓝 x) _
  simp only [map_prod,map_pow,hd]

theorem Generated.unit {x : X} [IsDomain (Stalk X x)] (h : Generated J π)
    {g : Stalk X x} {f : X → ℂ} (hs : J.stalkIdeal x = Ideal.span {g})
    (hg : stalkToGerm 𝓘(ℂ,E) ω X x g = (f : (𝓝 x).Germ ℂ)) :
    ∃ u : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω u x ∧ u x ≠ 0 ∧
      (∀ᶠ y in 𝓝 x, π y = u y * f y) ∧
      ∀ᶠ y in 𝓝 x, ∀ b : Stalk X y,
        stalkToGerm 𝓘(ℂ,E) ω X y b = (f : (𝓝 y).Germ ℂ) →
          J.stalkIdeal y = Ideal.span {b} := by
  obtain ⟨s,hs',hs''⟩ := h x
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp (hs.symm.trans hs')
  obtain ⟨u,hu,W,hw,hU⟩ := (mem_range_stalkToGerm_iff 𝓘(ℂ,E) ω X x
    (stalkToGerm 𝓘(ℂ,E) ω X x v.val)).mp ⟨v.val,rfl⟩
  have hn := (unit_iff hu).mp v.isUnit
  have he : ∀ᶠ y in 𝓝 x, π y = u y * f y := by
    apply (Germ.coe_eq (f := π) (g := u * f) (l := 𝓝 x)).mp
    rw [← hs'',← hv,map_mul,hg,hu,mul_comm]
    exact (map_mul (Germ.coeRingHom (𝓝 x)) u f).symm
  refine ⟨u,hU.contMDiffAt (W.isOpen.mem_nhds hw),hn,he,?_⟩
  filter_upwards [he.eventually_nhds,W.isOpen.mem_nhds hw,
    (hU.continuousOn.continuousAt (W.isOpen.mem_nhds hw)).eventually_ne hn]
      with y hy hyW hny
  intro b hb
  obtain ⟨t,ht,ht'⟩ := h y
  obtain ⟨a,ha⟩ := (mem_range_stalkToGerm_iff 𝓘(ℂ,E) ω X y
    (u : (𝓝 y).Germ ℂ)).mpr ⟨u,rfl,W,hyW,hU⟩
  change Stalk X y at a
  have ht'' : t = a * b := by
    apply stalkToGerm_injective 𝓘(ℂ,E) ω X y
    rw [ht',map_mul,ha,hb]
    exact (Germ.coe_eq.mpr (show π =ᶠ[𝓝 y] u * f from hy)).trans
      (map_mul (Germ.coeRingHom (𝓝 y)) u f)
  rw [ht,ht'',Ideal.span_singleton_mul_left_unit ((unit_iff ha).mpr hny)]

end UniformSkoda.Principal
