module

public import UniformSkoda.Principal.Finite

/-!
# The labelled boundary on a proper principalization

Over the compact set use the final stage of one finite succession.
The image labels recover the original global proper space. They never
identify two coordinate axes in any one of the adapted charts.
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

variable (P : AnalyticManifold.ExtensionCompatibleFamily X) (K : Compacts X)

theorem commutes (y : (P.seq K).last) :
    P.map (P.toSpace K y) = X.inclusion (P.nhd K) ((P.seq K).composite y) := by
  rw [← ContMDiffMap.comp_apply,P.map_toSpace]
  rfl

theorem lands (y : (P.seq K).last) : P.map (P.toSpace K y) ∈ P.nhd K := by
  rw [commutes]
  exact ((P.seq K).composite y).property

theorem injective : Function.Injective (P.toSpace K) :=
  fun y z => (P.toSpace_isIso K).2.injOn (lands P K y) (lands P K z)

theorem local_iso (y : (P.seq K).last) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ω (P.toSpace K) y :=
  (P.toSpace_isIso K).1 ⟨y,lands P K y⟩

theorem in_range {x : P.space} (hx : P.map x ∈ K) : x ∈ range (P.toSpace K) := by
  obtain ⟨y,_,hy⟩ := (P.toSpace_isIso K).2.surjOn
    (show x ∈ P.map ⁻¹' (P.nhd K : Set X) from P.subset_nhd K hx)
  exact ⟨y,hy⟩

/-- The stalk description on the last stage controls the original
projection, by functoriality of the stalk maps. -/
theorem labelled (ψ : E ≃L[ℂ] (Fin n → ℂ)) (hp : J.IsLocallyFinitelyPrincipalizedBy P)
    (hπ : Generated J π) :
    ∃ (I : Type u) (C : I → Set P.space) (m : I → ℕ),
      ∀ x, P.map x ∈ K → Adapted P.space n (π ∘ P.map) C m x := by
  obtain ⟨k,φ,H,hH,_,hf⟩ := hp.isMulBoundaryMonomial_pullback K
  have hk : k = n := by
    simpa only [Module.finrank_pi,Fintype.card_fin] using
      (φ.symm.trans ψ).toLinearEquiv.finrank_eq
  subst k
  let L := P.seq K
  let I := (J.restrict (P.nhd K)).pullback L.composite L.composite.contMDiff
  have hI : Generated I ((π ∘ P.map) ∘ P.toSpace K) := by
    have he : (π ∘ P.map) ∘ P.toSpace K =
        (π ∘ X.inclusion (P.nhd K)) ∘ L.composite := funext fun y =>
      congrArg π (commutes P K y)
    rw [he]
    exact (hπ.pullback _).pullback _
  have hfact (x : L.last) : Factored I H x := by
    obtain ⟨s,a,hs,ha⟩ := hf x
    refine ⟨s,a,hs,?_⟩
    rwa [IdealSheaf.stalkIdeal_top,Ideal.top_mul] at ha
  refine ⟨H.ι × ℕ,fun i => P.toSpace K '' locus I H i,Prod.snd,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := in_range P K hx
  exact (adapted hH (hfact y) hI).transport (local_iso P K y) (injective P K)

end UniformSkoda.Principal
