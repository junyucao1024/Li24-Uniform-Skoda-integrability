module

public import UniformSkoda.Blowup.System
public import Hironaka.Manifold.BlowUp.Charts

/-!
# Generators and left inverses in an adapted blowup chart
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Blowup

open Manifold IsManifold TopologicalSpace Toroidal Reduction UniformSkoda.TestFunction Principal
open scoped Manifold ContDiff

universe u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X Y : AnalyticManifold.{u} ℂ E} {J : AnalyticManifold.IdealSheaf X}
    {π : AnalyticMap Y X} {x : X} {y : Y} {n c : ℕ}
    {ψ : E ≃L[ℂ] (Fin n → ℂ)}

variable {e : OpenPartialHomeomorph X E} {σ : Fin c ↪ Fin n} {i : Fin c}
    {Φ : OpenPartialHomeomorph Y E}

theorem adapted_spans (hj : IsIdealSheafOf ψ J.support c J)
    (he : IsAdaptedChart ψ J.support e σ) (i : Fin c) (hx : x ∈ e.source) :
    Generates J (fun k t => ψ (e t) (σ (Equiv.optionSubtypeNe i k))) x := by
  let a := Equiv.optionSubtypeNe i
  let s := fun j => coord E ψ e he.1 hx (σ j)
  have hg (j) : stalkToGerm 𝓘(ℂ,E) ω X x (s j) =
      ((fun t : X => ψ (e t) (σ j)) : (𝓝 x).Germ ℂ) := by
    dsimp [s]
    rw [stalkToGerm_coord]
    apply Germ.coe_eq.mpr
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [extendSection_of_mem ℂ E _ hy]
    rfl
  refine ⟨s ∘ a,?_,fun k => hg (a k)⟩
  have hr : Set.range (s ∘ a) = Set.range s := a.surjective.range_comp s
  rw [hr]
  by_cases h : x ∈ J.support
  · exact hj.2 e σ he x hx h
  have hx' : J.stalkIdeal x = ⊤ := not_ne_iff.mp h
  obtain ⟨j,hj'⟩ := not_forall.mp (mt (he.2 x hx).mpr h)
  rw [hx']
  exact (top_unique ((Ideal.span_singleton_eq_top.mpr ((unit_iff (hg j)).mpr hj')).ge.trans
    (Ideal.span_mono (singleton_subset_iff.mpr (mem_range_self j))))).symm

abbrev Other (i : Fin c) := {k : Fin c // k ≠ i}

@[expose] def restore (ψ : E ≃L[ℂ] (Fin n → ℂ)) (σ : Fin c ↪ Fin n)
    (i : Fin c) (p : E × (Other i → ℂ)) (j : Fin n) : ℂ :=
  if h : ∃ k : Other i, σ k.val = j then p.2 h.choose else ψ p.1 j

theorem hol_restore :
    ContDiff ℂ ω (restore ψ σ i) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : ∃ k : Other i, σ k.val = j
  · simp only [restore,dite_eq_left h]
    fun_prop
  simp only [restore,dite_eq_right h]
  fun_prop

@[expose] def ratios (ψ : E ≃L[ℂ] (Fin n → ℂ)) (σ : Fin c ↪ Fin n)
    (i : Fin c) (Φ : OpenPartialHomeomorph Y E) (z : Y) (k : Other i) : ℂ :=
  ψ (Φ z) (σ k.val)

theorem restore_ratios (hΦ : IsBlowUpChart ψ π e σ i Φ) (hy : y ∈ Φ.source) :
    restore ψ σ i (e (π y),ratios ψ σ i Φ y) = ψ (Φ y) := by
  funext j
  by_cases h : ∃ k : Other i, σ k.val = j
  · simp only [restore,dite_eq_left h,ratios,h.choose_spec]
  have hn : ¬ ∃ k : Fin c, k ≠ i ∧ σ k = j := by
    rintro ⟨k,hk,e⟩
    exact h ⟨⟨k,hk⟩,e⟩
  simp only [restore,dite_eq_right h,hΦ.comm _ hy,blowUpChartMap,ite_eq_right hn]

theorem inverse_chart (hΦ : IsBlowUpChart ψ π e σ i Φ) (hy : y ∈ Φ.source) :
    HasAnalyticLeftInverseAt E (E × (Other i → ℂ))
        (fun z => (e (π z),ratios ψ σ i Φ z)) y := by
  refine ⟨Φ.symm ∘ ψ.symm ∘ restore ψ σ i,?_,?_⟩
  · apply (contMDiffAt_symm_of_mem_maximalAtlas hΦ.mem_maximalAtlas
      (Φ.map_source hy)).comp_of_eq
    · exact (ψ.symm.contDiff.comp hol_restore).contDiffAt.contMDiffAt
    simp only [Function.comp_apply,restore_ratios hΦ hy,ψ.symm_apply_apply]
  filter_upwards [Φ.open_source.eventually_mem hy] with z hz
  simp only [Function.comp_apply,restore_ratios hΦ hz,ψ.symm_apply_apply,Φ.left_inv hz]

theorem hol_ratios (hΦ : IsBlowUpChart ψ π e σ i Φ) (hy : y ∈ Φ.source) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Other i → ℂ) ω (ratios ψ σ i Φ) y := by
  apply contMDiffAt_pi_module_iff.mpr
  intro k
  have h : ContDiff ℂ ω (fun t : E => ψ t (σ k.val)) := by fun_prop
  exact h.contDiffAt.contMDiffAt.comp y
    (contMDiffAt_of_mem_maximalAtlas hΦ.mem_maximalAtlas hy)

end UniformSkoda.Blowup
