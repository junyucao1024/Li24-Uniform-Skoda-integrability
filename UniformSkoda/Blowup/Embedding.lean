module

public import UniformSkoda.Blowup.Comparison

/-!
# Restricting backgrounds along holomorphic embeddings

On an open locus of immersions the doubled pullback is strictly positive
and still dominates the original form after subtracting one copy. Only
that open locus is used in the comparison.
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
    {K : Background E X} {L : Background G Y} {g : Y → X} {T W : Set Y}

theorem congr_map (h : Dominates K L g) {g' : Y → X} (he : EqOn g g' L.domain) :
    Dominates K L g' := by
  have hh (y) (hy : y ∈ L.domain) : g =ᶠ[𝓝 y] g' :=
    (L.isOpen.eventually_mem hy).mono fun _ hz => he hz
  refine ⟨fun y hy => (h.hol y hy).congr_of_eventuallyEq (hh y hy).symm,?_⟩
  intro V hv
  obtain ⟨U,hu,hm,hp⟩ := h.compare V hv
  refine ⟨U,hu,fun y hy => (he ⟨V,hv,hy⟩) ▸ hm hy,?_⟩
  intro y hy a ha ha'
  apply strict_congr (hp y hy a ha ha')
  filter_upwards [hh y ⟨V,hv,hy⟩] with z hz
  simp only [hz]

theorem lift_near (ho : IsOpen W)
    (hg : ∀ y ∈ W, ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,E) ω g y)
    (hi : ∀ y ∈ W, HasAnalyticLeftInverseAt G E g y) (ht : T ⊆ W)
    (hm : MapsTo g T K.domain) :
    ∃ L : Background G Y, T ⊆ L.domain ∧ L.domain ⊆ W ∧ Dominates K L g := by
  have hc : ContinuousOn g W := fun y hy => (hg y hy).continuousAt.continuousWithinAt
  let V (A : Snc.Frame X) : Snc.Frame Y := {
    domain := W ∩ g ⁻¹' A.domain
    isOpen := hc.isOpen_inter_preimage ho A.isOpen
    pot y := 2 * A.pot (g y)
    continuous := continuousOn_const.mul (A.continuous.comp (hc.mono inter_subset_left)
      fun _ h => h.2) }
  have hs (A) (hA : A ∈ K.frames) (y) (hy : y ∈ (V A).domain) : Strict G (A.pot ∘ g) y :=
    strict_embed (K.strict _ hA (g y) hy.2) (hg y hy.1) (hi y hy.1)
  let L : Background G Y := {
    frames := V '' K.frames
    strict := by
      rintro _ ⟨A,hA,rfl⟩ y hy
      exact strict_scale (hs A hA y hy) (by norm_num : (0 : ℝ) < 2)
    agree := by
      rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩ y hy D _ _ f z he hf v
      subst y
      have hA' := (hs A hA _ hy.1 rfl hf).1.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
      have hB' := (hs B hB _ hy.2 rfl hf).1.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
      exact (levi_const_mul hA' 2 v).trans ((congrArg (2 * ·)
        (K.agree _ hA _ hB _ ⟨hy.1.2,hy.2.2⟩ rfl
          ((hg _ hy.1.1).comp z hf) v)).trans (levi_const_mul hB' 2 v).symm) }
  have hsub : L.domain ⊆ W := by
    rintro y ⟨_,⟨A,_,rfl⟩,hy⟩
    exact hy.1
  refine ⟨L,?_,hsub,fun _ hy => hg _ (hsub hy),?_⟩
  · intro y hy
    obtain ⟨A,hA,h⟩ := hm hy
    exact ⟨_,⟨A,hA,rfl⟩,ht hy,h⟩
  rintro _ ⟨A,hA,rfl⟩
  refine ⟨A,hA,fun _ hy => hy.2,?_⟩
  intro y hy t _ ht'
  apply strict_congr (strict_scale (hs A hA y hy) (by linarith : 0 < 2-t))
  exact Eventually.of_forall fun z => sub_mul _ _ _

theorem lift_immersion (hg : ContMDiff 𝓘(ℂ,G) 𝓘(ℂ,E) ω g)
    (hi : ∀ y, HasAnalyticLeftInverseAt G E g y) : Liftable G E g := by
  intro K T _ hm
  obtain ⟨L,hL,_,h⟩ := lift_near isOpen_univ (fun y _ => hg y) (fun y _ => hi y)
    (subset_univ T) hm
  exact ⟨L,hL,h⟩

theorem lift_empty (g : Y → X) (K : Background E X) (hs : ¬T.Nonempty) :
    ∃ L : Background G Y, T ⊆ L.domain ∧ Dominates K L g := by
  let L : Background G Y := ⟨∅,fun _ h => h.elim,fun _ h => h.elim⟩
  refine ⟨L,fun y hy => (hs ⟨y,hy⟩).elim,?_,fun _ h => h.elim⟩
  rintro y ⟨V,hV,_⟩
  exact hV.elim

end UniformSkoda.Blowup
