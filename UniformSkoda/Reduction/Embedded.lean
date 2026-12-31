module

public import UniformSkoda.Reduction.Saturation
public import Hironaka.Manifold.Resolution.Defs
import Hironaka.Manifold.IdealSheaf.Pullback
import Hironaka.Manifold.Snc.Coherence
import Hironaka.Resolution.Analytic.ModelTransport.Family
import Hironaka.Resolution.Analytic.Wlo09.EmbeddedDesingGlobal
import Hironaka.Resolution.Analytic.Wlo09.EmbeddedDesingularization

/-!
# Embedded resolution of a family across the deleted locus

First form the reduced closure by saturation. Embedded desingularization
modifies the ambient manifold only over the singular locus of the closure.
The strict transform is exactly the closure of the lifted punctured family.
This last fact uses transversality to rule out components supported entirely
on the exceptional divisor.
-/

public section

open Manifold Set Filter
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Reduction

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n : ℕ} {M N : AnalyticManifold.{u} ℂ E}

private theorem dense_off_transverse_divisor {B Y : AnalyticManifold.IdealSheaf M}
    (h : B.IsSncBoundaryTransversalTo Y) :
    Y.support ⊆ closure (Y.support \ B.support) := by
  classical
  obtain ⟨k, ψ, G, hG, rfl, ha⟩ := h
  rw [hG.cosupport_idealSheaf]
  intro x hx
  obtain ⟨c, φ, σ, ι, had, hs, ht⟩ := ha x hx
  have hφ := hs.2.1
  let v : Fin k → ℂ := fun i => if i ∈ range σ then 0 else 1
  let g : ℂ → E := fun s => ψ.symm (ψ (φ x) + s • v)
  have hg : Continuous g :=
    ψ.symm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : g 0 = φ x := by simp [g]
  have hlim : Tendsto g (𝓝[≠] 0) (𝓝 (φ x)) := by
    simpa only [hg0] using (hg.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  have hlim' : Tendsto (φ.symm ∘ g) (𝓝[≠] 0) (𝓝 x) := by
    simpa only [φ.left_inv hφ] using
      (φ.continuousAt_symm (φ.map_source hφ)).tendsto.comp hlim
  let C := ⋃ j : {j // x ∉ G.hyp j}, G.hyp j.val
  have hc : IsClosed C :=
    (hG.2.1.comp_injective Subtype.val_injective).isClosed_iUnion
      fun j => (hG.1 j.val).isClosed
  have hxc : x ∈ Cᶜ := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact j.property hj
  apply mem_closure_of_tendsto hlim'
  filter_upwards [hlim' (hc.isOpen_compl.mem_nhds hxc),
    hlim (φ.open_target.mem_nhds (φ.map_source hφ)), self_mem_nhdsWithin]
    with s hsC hsφ hs0
  have hmem := φ.map_target hsφ
  have hcoord : ψ (φ (φ.symm (g s))) = ψ (φ x) + s • v := by
    rw [φ.right_inv hsφ]
    exact ψ.apply_symm_apply _
  refine ⟨(had.2 _ hmem).mpr ?_, ?_⟩
  · intro i
    rw [hcoord]
    simp [v, (had.2 _ hφ).mp hx i]
  · intro hm
    obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    have hxj : x ∈ G.hyp j := by
      by_contra hn
      exact hsC (mem_iUnion.mpr ⟨⟨j, hn⟩, hj⟩)
    let j' : {i // x ∈ G.hyp i} := ⟨j, hxj⟩
    have he := (hs.2.2.1 j' _ hmem).mp hj
    rw [hcoord] at he
    have hx0 := (hs.2.2.1 j' x hφ).mp hxj
    apply hs0
    change s = 0
    simpa only [Pi.add_apply, Pi.smul_apply, hx0, zero_add, smul_eq_mul, v, ite_eq_right (ht j'),
      mul_one] using he

private theorem lift_closure {π : AnalyticMap N M} {x : N} {S : Set M}
    (hi : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω π x) (hx : π x ∈ closure S) :
    x ∈ closure (π ⁻¹' S) := by
  have : NeBot (𝓝[S] (π x)) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hl : Tendsto hi.localInverse (𝓝[S] (π x)) (𝓝 x) := by
    simpa only [hi.localInverse_left_inv hi.localInverse_mem_target] using
      hi.continuousAt_localInverse.tendsto.mono_left (nhdsWithin_le_nhds (s := S))
  apply mem_closure_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hi.localInverse_open_source.mem_nhds hi.localInverse_mem_source)]
    with y hy hy'
  rwa [mem_preimage, hi.localInverse_right_inv hy']

private theorem eq_off_divisor {J Y B : AnalyticManifold.IdealSheaf M}
    (h : AnalyticManifold.IdealSheaf.IsMulBoundaryMonomial J Y B) (x : M)
    (hx : x ∉ B.support) : x ∈ Y.support ↔ x ∈ J.support := by
  obtain ⟨_, _, G, hG, rfl, hJ⟩ := h
  rw [hG.cosupport_idealSheaf] at hx
  obtain ⟨s, α, hs, he⟩ := hJ x
  have hse : s = ∅ := Finset.eq_empty_of_forall_notMem fun j hj =>
    hx (mem_iUnion.mpr ⟨j, hs j hj⟩)
  rw [IdealSheaf.mem_support, IdealSheaf.mem_support, he, hse, Finset.prod_empty, mul_one]

private theorem iso_over_subset {π : AnalyticMap N M} {S T : Set M}
    (hi : π.IsIsoOver T) (hst : S ⊆ T) : π.IsIsoOver S := by
  refine ⟨fun x => hi.1 ⟨x, hst x.property⟩, mapsTo_preimage _ _, hi.2.injOn.mono
    (preimage_mono hst), ?_⟩
  intro x hx
  obtain ⟨y, _, hy⟩ := hi.2.surjOn (hst hx)
  exact ⟨y, show π y ∈ S by rwa [hy], hy⟩

/-- Li §3.2, embedded resolution before fixing the dimension of the strict
transform. The ambient map is proper and isomorphic over the whole punctured
base. Its strict transform is smooth and covers the closure of the original
family. -/
theorem exists_embedded_succession (ψ : E ≃L[ℂ] (Fin n → ℂ))
    (J F : AnalyticManifold.IdealSheaf M) (hreg : J.support \ F.support ⊆ J.regularLocus) :
    ∃ (A : AnalyticManifold.ExtensionCompatibleFamily M) (Y : Set A.space),
      let π := A.map
      IsProperMap π ∧ π.IsIsoOver F.supportᶜ ∧
      Y = closure (π ⁻¹' (J.support \ F.support)) ∧
      Y \ π ⁻¹' F.support = π ⁻¹' (J.support \ F.support) ∧
      π '' Y = closure (J.support \ F.support) ∧
      ∃ (k : ℕ) (ψ' : E ≃L[ℂ] (Fin k → ℂ)), ∀ x ∈ Y,
        ∃ (c : ℕ) (φ : OpenPartialHomeomorph A.space E) (σ : Fin c ↪ Fin k),
          x ∈ φ.source ∧ IsAdaptedChart ψ' Y φ σ := by
  have : FiniteDimensional ℂ E := ψ.symm.toLinearEquiv.finiteDimensional
  obtain ⟨K, hK, heq, hcl, hsing⟩ := exists_reduced_closure ψ J F hreg
  let T : AnalyticManifold.EmbeddedPair.{u, v} ℂ := ⟨E, M, K, hK⟩
  obtain ⟨R, hR, _⟩ := AnalyticManifold.exists_embeddedDesingularization.{u, v} ℂ
  let A : AnalyticManifold.ExtensionCompatibleFamily M := R T
  have h : K.IsLocallyFinitelyDesingularizedBy A := hR T
  obtain ⟨B, Y, hglob⟩ := h.exists_isGloballyDesingularizedBy
  have hB := hglob.support_eq h.isDesingularizedBy_seq
  have htrans := hglob.isSncBoundaryTransversalTo
  have hi : A.map.IsIsoOver F.supportᶜ :=
    iso_over_subset h.isIsoOver_compl_sing (compl_subset_compl.mpr hsing)
  have hs (x : A.space) (hx : x ∉ B.support) : x ∈ Y.support ↔ A.map x ∈ K.support := by
    rw [eq_off_divisor hglob.isMulBoundaryMonomial x hx, IdealSheaf.support_pullback]
    rfl
  have hp (x : A.space) (hx : A.map x ∉ F.support) : x ∈ Y.support ↔ A.map x ∈ J.support := by
    have hb : x ∉ B.support := by
      rw [hB]
      exact fun hm => hx (hsing hm)
    rw [hs x hb, IdealSheaf.mem_support, IdealSheaf.mem_support, heq _ hx]
  have hoff : Y.support \ A.map ⁻¹' F.support = A.map ⁻¹' (J.support \ F.support) := by
    ext x
    exact ⟨fun hx => ⟨(hp x hx.2).mp hx.1, hx.2⟩, fun hx => ⟨(hp x hx.2).mpr hx.1, hx.2⟩⟩
  have hY : Y.support = closure (A.map ⁻¹' (J.support \ F.support)) := by
    apply Set.Subset.antisymm
    · refine (dense_off_transverse_divisor htrans).trans (closure_minimal ?_ isClosed_closure)
      rintro x ⟨hx, hb⟩
      have hk := (hs x hb).mp hx
      rw [hcl] at hk
      rw [hB] at hb
      exact lift_closure (h.isIsoOver_compl_sing.1 ⟨x, hb⟩) hk
    · rw [← hoff]
      exact closure_minimal sdiff_subset Y.isClosed_support
  refine ⟨A, Y.support, h.isProperMap, hi, hY, hoff, ?_, ?_⟩
  · refine Set.Subset.antisymm ?_ (closure_minimal ?_ (h.isProperMap.isClosedMap _ Y.isClosed_support))
    · rw [hY]
      exact (image_closure_subset_closure_image h.isProperMap.continuous).trans
        (closure_mono (image_preimage_subset _ _))
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := hi.2.surjOn hx.2
      exact ⟨y, (hp y hy).mpr hx.1, rfl⟩
  · obtain ⟨k, ψ', _, _, _, had⟩ := htrans
    refine ⟨k, ψ', fun x hx => ?_⟩
    obtain ⟨c, φ, σ, _, hφ, hs', _⟩ := had x hx
    exact ⟨c, φ, σ, hs'.2.1, hφ⟩

/-- Forget the blowup sequence when only the resulting map is needed. -/
theorem exists_embedded_resolution (ψ : E ≃L[ℂ] (Fin n → ℂ))
    (J F : AnalyticManifold.IdealSheaf M) (hreg : J.support \ F.support ⊆ J.regularLocus) :
    ∃ (N : AnalyticManifold.{u} ℂ E) (π : AnalyticMap N M) (Y : Set N),
      IsProperMap π ∧ π.IsIsoOver F.supportᶜ ∧
      Y = closure (π ⁻¹' (J.support \ F.support)) ∧
      Y \ π ⁻¹' F.support = π ⁻¹' (J.support \ F.support) ∧
      π '' Y = closure (J.support \ F.support) ∧
      ∃ (k : ℕ) (ψ' : E ≃L[ℂ] (Fin k → ℂ)), ∀ x ∈ Y,
        ∃ (c : ℕ) (φ : OpenPartialHomeomorph N E) (σ : Fin c ↪ Fin k),
          x ∈ φ.source ∧ IsAdaptedChart ψ' Y φ σ := by
  obtain ⟨A,Y,h⟩ := exists_embedded_succession ψ J F hreg
  exact ⟨A.space,A.map,Y,h⟩

end UniformSkoda.Reduction
