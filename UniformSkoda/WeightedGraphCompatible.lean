module

public import UniformSkoda.WeightedGraphUnique
public import UniformSkoda.WeightedTransition

/-!
# Compatibility of graph volumes for a canonical form

Li, (1)–(2), §3.1. At a point on the overlap, an inverse to the second
ambient parametrization gives the ambient transition. Graph uniqueness
identifies its independent part with the transition on the fibre. The
coefficient of the same local top form transforms by the full ambient
determinant. Dividing by the first partial derivative leaves exactly the
Jacobian of the fibre transition, so the two densities agree.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace UniformSkoda

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {n d : ℕ} {s : ℂ}
    {p q p' q' : ℕ}

/-- A change of ambient parametrization transforms the intrinsic
coefficient by the determinant in the two ordered frames. -/
theorem CanonicalForm.coefficient_transition (Ω : CanonicalForm M S t d)
    (h : p + q + 1 = d) (h' : p' + q' + 1 = d) {e : Ambient p q → S}
    {f : Ambient p' q' → S} {ϕ : Ambient p q → Ambient p' q'} {w : Ambient p q}
    (hf : ParametrizesAt M f (ϕ w)) (ht : t (f (ϕ w)) ≠ 0)
    (hϕ : DifferentiableAt ℂ ϕ w) (heq : e =ᶠ[𝓝 w] f ∘ ϕ) :
    Ω.coefficient h e w = Ω.coefficient h' f (ϕ w) *
      (LinearMap.toMatrix (ambientBasis h) (ambientBasis h') (fderiv ℂ ϕ w).toLinearMap).det := by
  have hx : (f (ϕ w)).val ∈ Ω.domain (e w) := by
    rw [show e w = f (ϕ w) from heq.eq_of_nhds]
    exact Ω.mem _
  rw [Ω.coefficient_eq h' f hf ht hx, CanonicalForm.coefficient,
    FormPatch.coefficient_congr _ t h (heq.fun_comp Subtype.val)]
  apply (Ω.patch (e w)).coefficient_comp_of_eq_dim t h' (Subtype.val ∘ f) h _ hϕ
  intro i
  have hc := (Ω.analytic_coord (e w) i).contMDiffAt ((Ω.isOpen _).mem_nhds hx)
  exact (contMDiffAt_iff_contDiffAt.mp (hc.comp (f := Subtype.val ∘ f) _ hf.1)).analyticAt.differentiableAt

namespace GraphChart

variable (C D : GraphChart M S t n s) (Ω : CanonicalForm M S t (n+1))

/-- An ambient transition with the correct centre induces a local
transition of the two graphs, with the required equality of real
densities in the common independent coordinates. -/
theorem local_transition {z : LogSpace C.p C.q} {w : LogSpace D.p D.q}
    (hz : z ∈ C.U) (hw : w ∈ D.U) {ϕ : Ambient C.p C.q → Ambient D.p D.q}
    (hϕ : DifferentiableAt ℂ ϕ (C.σ z)) (hϕz : ϕ (C.σ z) = D.σ w)
    (he : C.f =ᶠ[𝓝 (C.σ z)] D.f ∘ ϕ) :
    ∃ ψ : LogSpace C.p C.q → LogSpace D.p D.q, ψ z = w ∧
      DifferentiableAt ℂ (flatten D.dim ∘ ψ ∘ (flatten C.dim).symm) (flatten C.dim z) ∧
      (D.f ∘ D.σ ∘ ψ =ᶠ[𝓝 z] C.f ∘ C.σ) ∧
      ‖C.relative Ω z‖ ^ 2 = ‖D.relative Ω w‖ ^ 2 *
        |(fderiv ℝ (flatten D.dim ∘ ψ ∘ (flatten C.dim).symm) (flatten C.dim z)).det| := by
  let ψ := independentProjection ∘ ϕ ∘ C.σ
  have hψ : independentProjection ∘ ϕ ∘ C.σ =ᶠ[𝓝 z] ψ := EventuallyEq.rfl
  have hσ := C.diff.differentiableAt (C.isOpen_U.mem_nhds hz)
  refine ⟨ψ, ?_, differentiableAt_flatten_transition C.dim D.dim hϕ hσ hψ, ?_, ?_⟩
  · exact (congrArg independentProjection hϕz).trans (D.proj w hw)
  · have hT : Tendsto (ϕ ∘ C.σ) (𝓝 z) (𝓝 (D.σ w)) := by
      rw [← hϕz]
      exact (hϕ.comp _ hσ).continuousAt
    filter_upwards [hT.eventually (D.eventually_eq_graph hw),
      he.comp_tendsto hσ.continuousAt, C.isOpen_U.eventually_mem hz] with x hx hxe hxu
    have hfx : C.f (C.σ x) = D.f (ϕ (C.σ x)) := hxe
    have htx : t (D.f (ϕ (C.σ x))) = s := by rw [← hfx]; exact C.base x hxu
    exact (congrArg D.f (hx.2 htx)).trans hfx.symm
  · have ht : DifferentiableAt ℂ ((fun y : S => t y) ∘ D.f) (ϕ (C.σ z)) := by
      rw [hϕz]
      exact (D.analytic.contDiffAt (D.isOpen_V.mem_nhds (D.maps hw))).analyticAt.differentiableAt
    have hproj : independentProjection ∘ C.σ =ᶠ[𝓝 z] id :=
      (C.isOpen_U.eventually_mem hz).mono C.proj
    have hs : (fun y : S => t y) ∘ C.f ∘ C.σ =ᶠ[𝓝 z] fun _ => s :=
      (C.isOpen_U.eventually_mem hz).mono C.base
    have hf : ϕ (C.σ z) ∈ D.V := hϕz.symm ▸ D.maps hw
    have hn : basePartial (fun y : S => t y) D.f (ϕ (C.σ z)) ≠ 0 := hϕz.symm ▸ D.partial_ne w hw
    have hcoeff := Ω.coefficient_transition C.dim_succ D.dim_succ
      (D.param _ hf).1 (D.param _ hf).2 hϕ he
    have hnorm := normSq_graph_transition C.dim D.dim ht hϕ hσ hproj hψ hs he
      (C.partial_ne z hz) hn hcoeff
    rw [hϕz] at hnorm
    exact hnorm

/-- Graph charts for the same canonical form satisfy the compatibility
condition of the measure construction. -/
theorem toVolumeChart_compatible
    (hD : ∀ w ∈ D.V, ∃ g : M → Ambient D.p D.q,
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient D.p D.q) ω g (D.f w) ∧
      g (D.f w) = w ∧ ∀ᶠ x : S in 𝓝 (D.f w), g x ∈ D.V ∧ D.f (g x) = x) :
    (C.toVolumeChart Ω).Compatible (D.toVolumeChart Ω) := by
  apply VolumeChart.compatible_of_local
  intro x hx y hy hxy
  let z := (flatten C.dim).symm x
  let w := (flatten D.dim).symm y
  have hz : z ∈ C.U := hx
  have hw : w ∈ D.U := hy
  have heq : C.f (C.σ z) = D.f (D.σ w) := hxy
  obtain ⟨g, hg, hgw, hgf⟩ := hD _ (D.maps hw)
  rw [← heq] at hg hgw hgf
  let ϕ := g ∘ Subtype.val ∘ C.f
  have hC := (C.param _ (C.maps hz)).1
  have hϕ : DifferentiableAt ℂ ϕ (C.σ z) :=
    (contMDiffAt_iff_contDiffAt.mp
      (hg.comp (f := Subtype.val ∘ C.f) _ hC.1)).analyticAt.differentiableAt
  have he : C.f =ᶠ[𝓝 (C.σ z)] D.f ∘ ϕ := by
    filter_upwards [hC.continuousAt.eventually hgf] with v hv
    exact hv.2.symm
  obtain ⟨ψ, hψ, hd, hem, hdet⟩ := C.local_transition D Ω hz hw hϕ hgw he
  have hx' : flatten C.dim z = x := ContinuousLinearEquiv.apply_symm_apply _ _
  have hy' : flatten D.dim w = y := ContinuousLinearEquiv.apply_symm_apply _ _
  rw [hx'] at hd hdet
  refine ⟨flatten D.dim ∘ ψ ∘ (flatten C.dim).symm, ?_, hd, ?_, hdet⟩
  · exact (congrArg (flatten D.dim) hψ).trans hy'
  · filter_upwards [hem.comp_tendsto
      ((flatten C.dim).symm.continuous.tendsto x)] with a ha
    change D.f (D.σ ((flatten D.dim).symm
      (flatten D.dim (ψ ((flatten C.dim).symm a))))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ha

end GraphChart

/-- A covering by the smooth fibre graphs yields a compatible volume
atlas as soon as their ambient parametrizations admit local inverses. -/
theorem CanonicalForm.graph_atlas (Ω : CanonicalForm M S t (n+1))
    (hinv : ∀ D : GraphChart M S t n s, ∀ w ∈ D.V, ∃ g : M → Ambient D.p D.q,
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient D.p D.q) ω g (D.f w) ∧
      g (D.f w) = w ∧ ∀ᶠ x : S in 𝓝 (D.f w), g x ∈ D.V ∧ D.f (g x) = x)
    (hcover : ∀ y : S, t y = s → ∃ D : GraphChart M S t n s, y ∈ (D.f ∘ D.σ) '' D.U) :
    VolumeChart.Atlas ((fun y : S => t y) ⁻¹' {s})
      (range fun D : GraphChart M S t n s => D.toVolumeChart Ω) := by
  constructor
  · rintro _ ⟨D, rfl⟩
    exact D.toVolumeChart_maps Ω
  · rintro _ ⟨D, rfl⟩
    exact D.toVolumeChart_opens Ω (hinv D)
  · intro y hy
    obtain ⟨D, hD⟩ := hcover y hy
    refine ⟨_, ⟨D, rfl⟩, ?_⟩
    change y ∈ (D.toVolumeChart Ω).target
    rwa [D.toVolumeChart_target Ω]
  · rintro _ ⟨C, rfl⟩ _ ⟨D, rfl⟩
    exact C.toVolumeChart_compatible D Ω (hinv D)

end UniformSkoda
