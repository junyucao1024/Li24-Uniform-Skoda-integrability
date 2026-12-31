module

public import UniformSkoda.Kahler.Data
public import UniformSkoda.Examples.ConicKahlerFS

/-!
# Kähler backgrounds on a neighbourhood of the special fibre

Test smoothness and the Levi form in holomorphic parameters. For a
parametrization with an analytic left inverse one needs strict
positivity. This formulation also works on embedded submanifolds.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open IsManifold UniformSkoda.TestFunction
open scoped ContDiff Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- A germ of holomorphic local embedding. -/
@[expose] def Embedded (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (f : H → X) (z : H) : Prop :=
  ∃ k : X → H, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,H) ω k (f z) ∧ k ∘ f =ᶠ[𝓝 z] id

/-- Positivity of a smooth local potential. -/
@[expose] def Strict (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (φ : X → ℝ) (x : X) : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] {f : H → X} {z : H}, f z = x →
    ContMDiffAt 𝓘(ℂ,H) 𝓘(ℂ,E) ω f z →
    ContDiffAt ℝ ∞ (φ ∘ f) z ∧ (∀ v, 0 ≤ levi (φ ∘ f) z v) ∧
      (Embedded E f z → ∀ v, v ≠ 0 → 0 < levi (φ ∘ f) z v)

/-- Chart agreement, including non-injective pullbacks. -/
@[expose] def Agree (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (φ ψ : X → ℝ) (x : X) : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] {f : H → X} {z : H}, f z = x →
    ContMDiffAt 𝓘(ℂ,H) 𝓘(ℂ,E) ω f z → ∀ v, levi (φ ∘ f) z v = levi (ψ ∘ f) z v

/-- A background may be defined just near the compact set in question. -/
structure Background (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] where
  frames : Set (Snc.Frame X)
  strict : ∀ V ∈ frames, ∀ x ∈ V.domain, Strict E V.pot x
  agree : ∀ V ∈ frames, ∀ W ∈ frames, ∀ x ∈ V.domain ∩ W.domain, Agree E V.pot W.pot x

namespace Background

@[expose] def domain (K : Background E X) := {x | ∃ V ∈ K.frames, x ∈ V.domain}

theorem isOpen (K : Background E X) : IsOpen K.domain := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨V,hV,hx⟩
  exact mem_of_superset (V.isOpen.mem_nhds hx) fun _ h => ⟨V,hV,h⟩

theorem kahler {I : Type*} {d : ℕ} (K : Background E X) (S : Snc.Family E X I d)
    (he : S.frames = K.frames) (hc : ∀ x, x ∈ K.domain) : S.KahlerPotentials where
  cover x := he.symm ▸ hc x
  smooth P V hV z hz hm :=
    (K.strict _ (he ▸ hV) _ hm (f := P.map) rfl (P.analytic _ hz)).1
  positive P V hV z hz hm := by
    apply (K.strict _ (he ▸ hV) _ hm (f := P.map) rfl (P.analytic _ hz)).2.2
    exact ⟨P.map.symm,P.inverse _ hz,P.map.eventually_left_inverse (P.source hz)⟩
  agree P V W hV hW z hz h h' :=
    K.agree V (he ▸ hV) W (he ▸ hW) _ ⟨h,h'⟩ (f := P.map) rfl (P.analytic _ hz)

end Background

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem Embedded.injective_param {f : H → X} {z : H} (hf : ContMDiffAt 𝓘(ℂ,H) 𝓘(ℂ,E) ω f z)
    (he : Embedded E f z) {g : X → G}
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,G) ω g (f z))
    {k : G → X} (hk : ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,E) ω k (g (f z)))
    (hl : k ∘ g =ᶠ[𝓝 (f z)] id) : Function.Injective (fderiv ℂ (g ∘ f) z) := by
  obtain ⟨l,hd,hi⟩ := he
  have h₀ : k (g (f z)) = f z := hl.self_of_nhds
  have h₁ := (contMDiffAt_iff_contDiffAt.mp (hd.comp_of_eq hk h₀)).analyticAt
  have h₂ := (contMDiffAt_iff_contDiffAt.mp (hg.comp z hf)).analyticAt
  have h : (l ∘ k) ∘ (g ∘ f) =ᶠ[𝓝 z] id := by
    refine EventuallyEq.trans ?_ hi
    filter_upwards [hf.continuousAt.eventually hl] with t ht
    exact congrArg l ht
  intro u v huv
  have he' := h.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z h₁.differentiableAt h₂.differentiableAt,fderiv_id] at he'
  have hv := congrArg (fderiv ℂ (l ∘ k) ((g ∘ f) z)) huv
  exact (show (ContinuousLinearMap.id ℂ H) u = (ContinuousLinearMap.id ℂ H) v by
    rw [← he'];exact hv)

theorem strict_of_parameters {φ : X → ℝ} {x : X} {g : X → G} {k : G → X}
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,G) ω g x)
    (hk : ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,E) ω k (g x))
    (hl : k ∘ g =ᶠ[𝓝 x] id) {p : G → ℝ} (he : φ =ᶠ[𝓝 x] p ∘ g)
    (hs : ContDiffAt ℝ ∞ p (g x)) (hp : ∀ v, v ≠ 0 → 0 < levi p (g x) v) :
    Strict E φ x := by
  intro H _ _ f z e hf
  subst x
  have ha := contMDiffAt_iff_contDiffAt.mp (hg.comp z hf)
  have hh : φ ∘ f =ᶠ[𝓝 z] p ∘ (g ∘ f) := he.comp_tendsto hf.continuousAt
  have hq (v) : levi (φ ∘ f) z v = levi p (g (f z)) (fderiv ℂ (g ∘ f) z v) :=
    (levi_congr hh v).trans (levi_comp (f := g ∘ f) (hs.of_le (by simp))
      (ha.of_le (by simp)) v)
  refine ⟨(hs.comp z ((ha.restrict_scalars ℝ).of_le (by simp : (∞ : ℕ∞ω) ≤ ω))).congr_of_eventuallyEq hh,?_,?_⟩
  · intro v
    rw [hq]
    by_cases h : fderiv ℂ (g ∘ f) z v = 0
    · simp [h,levi,second]
    exact (hp _ h).le
  intro h v hv
  rw [hq]
  exact hp _ (fun e => hv (Embedded.injective_param hf h hg hk hl (e.trans (map_zero _).symm)))

end UniformSkoda.Toroidal
