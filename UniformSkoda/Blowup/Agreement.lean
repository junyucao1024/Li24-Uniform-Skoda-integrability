module

public import UniformSkoda.Blowup.Positive

/-!
# Compatibility across the exceptional divisor

Outside the centre both vectors are ordinary quotients of the same
weighted generators. The quotient of the two pivots extends analytically
by the ideal identity. Density and nonvanishing make it a unit.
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

universe v
variable {B : Type v} [Fintype B] {S : B → System J π} {b : B}

theorem continuous_near {g : Y → ℂ} (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω g y) :
    ∀ᶠ z in 𝓝 y, ContinuousAt g z := by
  let e := chartAt E y
  have hy : y ∈ e.source := mem_chart_source _ _
  have he : e ∈ maximalAtlas 𝓘(ℂ,E) ω Y := chart_mem_maximalAtlas _
  have ha : AnalyticAt ℂ (g ∘ e.symm) (e y) :=
    (contMDiffAt_iff_contDiffAt.mp (hg.comp_of_eq
      (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hy)) (e.left_inv hy))).analyticAt
  filter_upwards [e.open_source.eventually_mem hy,
    (e.continuousAt hy).eventually ha.eventually_analyticAt] with z hz h
  exact (h.continuousAt.comp (e.continuousAt hz)).congr_of_eventuallyEq
    ((e.eventually_left_inverse hz).mono fun _ h => (congrArg g h).symm)

namespace Lift

variable {a : B} {w z : Y} (L : Lift S b y) (R : Lift S a w)

theorem cancel (hl : L.Good z) (hr : R.Good z) (hn : π z ∉ J.support)
    {t : ℂ} (ht : (S a).pivot z = (S b).pivot z * t) :
    L.vector z = t • R.vector z := by
  have he := hl.divides.symm.trans hr.divides
  rw [ht,mul_smul] at he
  exact smul_right_injective _ ((S b).pivot_ne hl.mem hn) he

theorem unit_change (hd : Dense (π ⁻¹' J.supportᶜ))
    (hl : ∀ᶠ q in 𝓝 z, L.Good q) (hr : ∀ᶠ q in 𝓝 z, R.Good q) :
    ∃ g : Y → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ω g z ∧ g z ≠ 0 ∧
      ∀ᶠ q in 𝓝 z, L.vector q = g q • R.vector q := by
  obtain ⟨g,hg,he⟩ := (S b).divide (S a) hl.self_of_nhds.mem hr.self_of_nhds.mem
  have fh : ∀ᶠ q in 𝓝 z, L.vector q = g q • R.vector q := by
    filter_upwards [continuous_near hg,eventually_eventually_nhds.mpr
      (hl.and (hr.and he))] with q hq h
    have hh := h.self_of_nhds
    refine tendsto_nhds_unique_of_frequently_eq (L.continuous_vector hh.1)
      (hq.smul (R.continuous_vector hh.2.1)) ?_
    exact ((mem_closure_iff_frequently.mp (hd q)).and_eventually h).mono fun p hp =>
      L.cancel R hp.2.1 hp.2.2.1 hp.1 hp.2.2.2
  refine ⟨g,hg,?_,fh⟩
  intro h
  exact hl.self_of_nhds.ne (fh.self_of_nhds.trans (by rw [h,zero_smul]))

theorem agree (hd : Dense (π ⁻¹' J.supportᶜ))
    (hl : ∀ᶠ q in 𝓝 z, L.Good q) (hr : ∀ᶠ q in 𝓝 z, R.Good q) :
    Agree E L.rel R.rel z := by
  obtain ⟨h,hh,hn,he⟩ := L.unit_change R hd hl hr
  intro G _ _ g u e hg v
  subst z
  have ha := (contMDiffAt_iff_contDiffAt.mp (hh.comp u hg)).analyticAt
  have hs := R.smooth_vector hr.self_of_nhds rfl hg
  exact fs_unit (f := R.vector ∘ g) (g := L.vector ∘ g) (hs.of_le (by simp))
    hr.self_of_nhds.ne ha hn (hg.continuousAt.eventually he) v

end Lift

end UniformSkoda.Blowup
