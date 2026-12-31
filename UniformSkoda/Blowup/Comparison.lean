module

public import UniformSkoda.Modification.Assembly
public import UniformSkoda.Reduction.Inverse

/-!
# Comparing Kähler forms along a sequence of maps

A comparison is only required over a neighbourhood of an arbitrary
compact set. At the next step use the image of that same compact set.
Thus no global uniform bound on a noncompact manifold is needed.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Blowup

open Manifold IsManifold TopologicalSpace Toroidal Reduction UniformSkoda.TestFunction
open scoped Manifold ContDiff

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {G Y : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace Y] [ChartedSpace G Y]
    {H Z : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [TopologicalSpace Z] [ChartedSpace H Z]

variable {φ : X → ℝ} {g : Y → X} {y : Y}
    {K : Background E X} {L : Background G Y} {P : Background H Z} {f : Z → Y}

theorem strict_scale {x : X} (h : Strict E φ x) {a : ℝ} (ha : 0 < a) :
    Strict E (fun z => a * φ z) x := by
  intro V _ _ u w hw hu
  obtain ⟨hd,hb,hp⟩ := h hw hu
  have he := levi_const_mul (hd.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) a
  exact ⟨contDiffAt_const.mul hd,fun v => (mul_nonneg ha.le (hb v)).trans_eq (he v).symm,
    fun hi v hv => (mul_pos ha (hp hi v hv)).trans_eq (he v).symm⟩

theorem strict_embed (h : Strict E φ (g y)) (hg : ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,E) ω g y)
    (hi : HasAnalyticLeftInverseAt G E g y) : Strict G (φ ∘ g) y := by
  intro V _ _ u w hw hu
  subst y
  obtain ⟨hd,hb,hp⟩ := h rfl (hg.comp w hu)
  refine ⟨hd,hb,fun he => hp ?_⟩
  exact hi.comp (show HasAnalyticLeftInverseAt V G u w from he) hu.continuousAt

theorem strict_congr {x : X} {ψ : X → ℝ} (h : Strict E φ x) (he : φ =ᶠ[𝓝 x] ψ) :
    Strict E ψ x := by
  intro V _ _ u w hw hu
  subst x
  obtain ⟨hd,hb,hp⟩ := h rfl hu
  have hh := he.comp_tendsto hu.continuousAt.tendsto
  exact ⟨hd.congr_of_eventuallyEq hh.symm,fun v => (hb v).trans_eq (levi_congr hh v),
    fun hi v hv => (hp hi v hv).trans_eq (levi_congr hh v)⟩

theorem strict_add_pull {ψ : Y → ℝ} (hψ : Strict G ψ y) (hφ : Strict E φ (g y))
    (hg : ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,E) ω g y) : Strict G (fun z => ψ z + φ (g z)) y := by
  intro V _ _ u w hw hu
  subst y
  obtain ⟨hd,hb,hp⟩ := hψ rfl hu
  obtain ⟨hd',hb',_⟩ := hφ rfl (hg.comp w hu)
  have he := levi_add (hd.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
    (hd'.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
  exact ⟨hd.add hd',fun v => (add_nonneg (hb v) (hb' v)).trans_eq (he v).symm,
    fun hi v hv => (add_pos_of_pos_of_nonneg (hp hi v hv) (hb' v)).trans_eq (he v).symm⟩

theorem compose (h : Dominates K L g) (h' : Dominates L P f) : Dominates K P (g ∘ f) := by
  have hm : MapsTo f P.domain L.domain := by
    rintro z ⟨W,hw,hz⟩
    obtain ⟨V,hv,hmap,_⟩ := h'.compare _ hw
    exact ⟨V,hv,hmap hz⟩
  refine ⟨fun z hz => (h.hol _ (hm hz)).comp z (h'.hol z hz),?_⟩
  intro W hw
  obtain ⟨V,hv,h₁,hs⟩ := h'.compare _ hw
  obtain ⟨U,hu,h₂,hs'⟩ := h.compare _ hv
  refine ⟨U,hu,h₂.comp h₁,?_⟩
  intro z hz t ht ht'
  apply strict_congr (strict_add_pull (hs z hz 1 zero_le_one le_rfl)
    (hs' _ (h₁ hz) t ht ht') (h'.hol z ⟨W,hw,hz⟩))
  exact Eventually.of_forall fun a => by simp only [Function.comp_apply]; ring

/-- Property of a holomorphic map over compact sets, used for both
successions in the desingularization. -/
@[expose] def Liftable (G E : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace G Y] [ChartedSpace E X]
    (g : Y → X) : Prop :=
  ∀ (K : Background E X) (T : Set Y), IsCompact T → MapsTo g T K.domain →
    ∃ L : Background G Y, T ⊆ L.domain ∧ Dominates K L g

theorem Liftable.comp (h : Liftable G E g) (h' : Liftable H G f) (hf : Continuous f) :
    Liftable H E (g ∘ f) := by
  intro K T hc hm
  obtain ⟨L,hL,hg⟩ := h K _ (hc.image hf) (by rintro _ ⟨z,hz,rfl⟩; exact hm hz)
  obtain ⟨P,hP,hf⟩ := h' L T hc (mapsTo_iff_image_subset.mpr hL)
  exact ⟨P,hP,compose hg hf⟩

end UniformSkoda.Blowup
