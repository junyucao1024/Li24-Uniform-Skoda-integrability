module

public import UniformSkoda.Modification.Step

/-!
# Restriction to an open neighbourhood carrying the auxiliary Kähler metric
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open IsManifold UniformSkoda.TestFunction
open scoped ContDiff Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MetricSpace X] [ChartedSpace E X]
  {I : Type*} {d : ℕ}


open TopologicalSpace

/-- A holomorphic map into an open subset can be tested in the ambient
manifold. The inclusion lemma with smooth regularity also works at ω. -/
theorem hol_into_open {G Y : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace Y] [ChartedSpace G Y] (U : Opens X) (f : Y → U) (y : Y) :
    ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,E) ω (Subtype.val ∘ f) y ↔
      ContMDiffAt 𝓘(ℂ,G) 𝓘(ℂ,E) ω f y := by
  rw [ContMDiffAt,ContMDiffAt]
  exact ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..

theorem restrict_chart [IsManifold 𝓘(ℂ,E) ω X] {e : OpenPartialHomeomorph X E}
    (he : e ∈ maximalAtlas 𝓘(ℂ,E) ω X) {U : Opens X} (hn : Nonempty U) :
    e.subtypeRestr hn ∈ maximalAtlas 𝓘(ℂ,E) ω U := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro x hx
    exact (contMDiffAt_subtype_iff.mpr
      (contMDiffAt_of_mem_maximalAtlas he hx.2)).contMDiffWithinAt
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  apply (hol_into_open U _ z).mp
  apply (contMDiffAt_symm_of_mem_maximalAtlas he
    (e.subtypeRestr_target_subset hn hz)).congr_of_eventuallyEq
  filter_upwards [(e.subtypeRestr hn).open_target.eventually_mem hz] with y hy
  exact e.subtypeRestr_symm_apply hn hy

theorem restrict_simple [IsManifold 𝓘(ℂ,E) ω X] {ψ : E ≃L[ℂ] Disc d} {π : X → ℂ}
    {C : I → Set X} {U : Opens X} (x : U) (h : Snc.SimpleAt ψ π C x.val) :
    Snc.SimpleAt ψ (π ∘ Subtype.val : U → ℂ) (fun i => Subtype.val ⁻¹' C i) x := by
  obtain ⟨e,he,hx,J,l,u,h0,ha,hn,hg⟩ := h
  refine ⟨e.subtypeRestr (show Nonempty U from ⟨x⟩),restrict_chart he _,⟨trivial,hx⟩,
    J,l,u ∘ Subtype.val,h0,contMDiffAt_subtype_iff.mpr ha,hn,?_⟩
  exact continuousAt_subtypeVal.eventually hg

theorem Embedded.val {U : Opens X} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : H → U} {z : H} (h : Embedded E f z) : Embedded E (Subtype.val ∘ f) z := by
  obtain ⟨k,hk,hi⟩ := h
  let l : X → H := Function.extend Subtype.val k (fun _ => 0)
  have he : (fun y : U => l y) = k :=
    funext fun _ => Subtype.val_injective.extend_apply k (fun _ => 0) _
  refine ⟨l,contMDiffAt_subtype_iff.mp ?_,?_⟩
  · rwa [he]
  exact (show l ∘ (Subtype.val ∘ f) = k ∘ f from
    congrArg (· ∘ f) he) ▸ hi

namespace Background

variable (K : Background E X)

abbrev region : Opens X := ⟨K.domain,K.isOpen⟩

@[expose] def frameOn (U : Opens X) (V : Snc.Frame X) : Snc.Frame U where
  domain := Subtype.val ⁻¹' V.domain
  isOpen := V.isOpen.preimage continuous_subtypeVal
  pot := V.pot ∘ Subtype.val
  continuous := V.continuous.comp continuous_subtypeVal.continuousOn fun _ hx => hx

@[expose] def restrict (U : Opens X) : Background E U where
  frames := frameOn U '' K.frames
  strict := by
    rintro _ ⟨V,hv,rfl⟩ x hx H _ _ f z rfl hf
    have hl := K.strict V hv _ hx rfl ((hol_into_open U f z).mpr hf)
    exact ⟨hl.1,hl.2.1,fun he => hl.2.2 he.val⟩
  agree := by
    rintro _ ⟨V,hv,rfl⟩ _ ⟨W,hw,rfl⟩ x hx H _ _ f z rfl hf
    exact K.agree V hv W hw _ hx rfl ((hol_into_open U f z).mpr hf)

theorem cover_region (x : K.region) : x ∈ (K.restrict K.region).domain := by
  obtain ⟨V,hv,hx⟩ := x.property
  exact ⟨frameOn _ V,⟨V,hv,rfl⟩,hx⟩

theorem restrict_normalized (U : Opens X) {T : Set X} (ht : T ⊆ U) {s : ℂ}
    {u : X → EReal} (hu : K.Normalized T s u) :
    (K.restrict U).Normalized (Subtype.val ⁻¹' T) s (u ∘ Subtype.val) := by
  have he : (Subtype.val : U → X) '' (Subtype.val ⁻¹' T) = T := by
    ext x
    exact ⟨by rintro ⟨_,h,rfl⟩; exact h,fun h => ⟨⟨_,ht h⟩,h,rfl⟩⟩
  refine ⟨hu.1.comp continuous_subtypeVal.continuousOn (fun _ hx => hx),
    by rw [image_comp,he,hu.2.1],?_⟩
  rintro _ ⟨V,hv,rfl⟩ Ω ho g hg hm
  exact hu.2.2 V hv Ω ho (Subtype.val ∘ g)
    ((contMDiff_subtypeVal (U := U)).comp_contMDiffOn hg) hm

end Background

end UniformSkoda.Toroidal
