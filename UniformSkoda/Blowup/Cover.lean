module

public import UniformSkoda.Blowup.Coordinates

/-!
# A projective presentation around each point of a monoidal transformation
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

theorem local_cutoff (ψ : E ≃L[ℂ] (Fin n → ℂ))
    {e : OpenPartialHomeomorph X E} (he : e ∈ maximalAtlas 𝓘(ℂ,E) ω X)
    {U : Set X} (ho : IsOpen U) (hs : U ⊆ e.source) (hx : x ∈ U) :
    ∃ b : Cutoff E U, b.ρ x = 1 := by
  refine Cutoff.exists_one (e.trans ψ.toHomeomorph.toOpenPartialHomeomorph)
    ho (fun _ hy => ⟨hs hy,trivial⟩) ?_ hx
  intro y hy
  exact ψ.contDiff.contDiffAt.contMDiffAt.comp y
    (show ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω e y from
      contMDiffAt_of_mem_maximalAtlas he (hs hy))

theorem unit_system (h : IsClosedSubmanifold ψ J.support c)
    (hb : IsBlowUp ψ J.support c π) (hn : π y ∉ J.support) :
    ∃ S : System J π, y ∈ S.region := by
  let e := chartAt E (π y)
  have he : e ∈ maximalAtlas 𝓘(ℂ,E) ω X := chart_mem_maximalAtlas _
  let U := e.source ∩ J.supportᶜ
  have ho : IsOpen U := e.open_source.inter h.isClosed.isOpen_compl
  have hs : U ⊆ e.source := inter_subset_left
  obtain ⟨b,hb'⟩ := local_cutoff ψ he ho hs (x := π y) ⟨mem_chart_source E _,hn⟩
  let V := {z : Y | b.ρ (π z) ≠ 0}
  have hv : IsOpen V := isOpen_ne_fun
    (b.continuous.comp π.contMDiff.continuous) continuous_const
  refine ⟨⟨Empty,e,he,U,ho,hs,b,fun _ _ => 1,fun _ hx => generates_one hx.2,V,hv,
      fun _ h => h,fun _ => 0,fun _ _ => contMDiffAt_const,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨g,hg,hi⟩ := HasAnalyticLeftInverseAt.of_localDiffeomorph
      (hb.isLocalDiffeomorphOn_compl ⟨z,(b.active hz).2⟩)
    refine ⟨g ∘ e.symm ∘ Prod.fst,?_,?_⟩
    · change ContMDiffAt 𝓘(ℂ,E × (Empty → ℂ)) 𝓘(ℂ,E) ω
        (g ∘ (e.symm ∘ Prod.fst)) (e (π z),0)
      apply hg.comp_of_eq
      · exact (contMDiffAt_symm_of_mem_maximalAtlas he
          (e.map_source (hs (b.active hz)))).comp (e (π z),0) contDiffAt_fst.contMDiffAt
      exact e.left_inv (hs (b.active hz))
    filter_upwards [hi,hv.eventually_mem hz] with w hw hw'
    exact (congrArg g (e.left_inv (hs (b.active hw')))).trans hw
  · rintro _ _ (_|k)
    · exact (mul_one (1 : ℂ)).symm
    exact k.elim
  show b.ρ (π y) ≠ 0
  rw [hb']
  exact one_ne_zero

theorem centre_system (h : IsClosedSubmanifold ψ J.support c)
    (hj : IsIdealSheafOf ψ J.support c J) (hb : IsBlowUp ψ J.support c π)
    (hn : π y ∈ J.support) : ∃ S : System J π, y ∈ S.region := by
  obtain ⟨e,σ,hx,he⟩ := h.exists_adaptedChart _ hn
  obtain ⟨i,Φ,hΦ,hy⟩ := hb.cover e σ he y hx
  obtain ⟨b,hb'⟩ := local_cutoff ψ he.1 e.open_source (Subset.refl _) hx
  let V := Φ.source ∩ {z : Y | b.ρ (π z) ≠ 0}
  have hv : IsOpen V := Φ.open_source.inter (isOpen_ne_fun
    (b.continuous.comp π.contMDiff.continuous) continuous_const)
  refine ⟨⟨Other i,e,he.1,e.source,e.open_source,Subset.refl _,b,_,
      fun _ ha => adapted_spans hj he i ha,V,hv,fun _ h => h.2,ratios ψ σ i Φ,
      fun _ hz => hol_ratios hΦ hz.1,fun _ hz => inverse_chart hΦ hz.1,?_⟩,
      hy,by exact hb'.trans_ne one_ne_zero⟩
  rintro z hz (_|k)
  · exact (mul_one _).symm
  simp only [direction,ratios,Equiv.optionSubtypeNe_some,Equiv.optionSubtypeNe_none,
    hΦ.comm _ hz.1,blowUpChartMap_apply_scaling,blowUpChartMap_apply_ratio _ _ k.property]

theorem system_cover (hp : π.IsMonoidalTransformation J) (y : Y) :
    ∃ S : System J π, y ∈ S.region := by
  obtain ⟨_,_,_,h,hj,hb⟩ := hp
  by_cases hn : π y ∈ J.support
  · exact centre_system h hj hb hn
  exact unit_system h hb hn

end UniformSkoda.Blowup
