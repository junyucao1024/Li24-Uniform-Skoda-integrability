module

public import UniformSkoda.Reduction.Embedded
public import Hironaka.Manifold.FiniteSuccession.Restrict.Bundle
import Hironaka.Manifold.Chart.Transport
import Hironaka.Manifold.LocalDiffeomorph
import Hironaka.Manifold.Submanifold.CodimUnique
import Hironaka.Manifold.Submanifold.Charts

/-!
# Dimension of the desingularized family

The punctured family is smooth of fixed codimension in its ambient
manifold. Pull back its adapted charts along the ambient isomorphism. By
density every adapted chart of the strict transform meets this locus, so
uniqueness of dimension forces the same codimension everywhere.
-/

public section

open Manifold Set
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Reduction

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n c : ℕ} {M N : AnalyticManifold.{u} ℂ E} {ψ : E ≃L[ℂ] (Fin n → ℂ)}

/-- Smoothness of a locally closed subspace expressed by adapted charts
of one specified codimension. -/
@[expose] def HasAdaptedCharts (ψ : E ≃L[ℂ] (Fin n → ℂ)) (S : Set M) (c : ℕ) : Prop :=
  ∀ x ∈ S, ∃ (φ : OpenPartialHomeomorph M E) (σ : Fin c ↪ Fin n),
    x ∈ φ.source ∧ IsAdaptedChart ψ S φ σ

private theorem pullback_adapted {π : AnalyticMap N M} {S U : Set M}
    (hi : π.IsIsoOver U) (hS : S ⊆ U) (h : HasAdaptedCharts ψ S c) :
    HasAdaptedCharts ψ (π ⁻¹' S) c := by
  intro y hy
  obtain ⟨φ, σ, hyφ, hφ⟩ := h (π y) hy
  obtain ⟨g, hyg, hg⟩ := (hi.1 ⟨y, hS hy⟩).exists_partialDiffeomorph
  have hge : g.symm '' (S ∩ g.symm.source) = π ⁻¹' S ∩ g.symm.target :=
    image_symm_eq_of_image_eq g (image_preimage_eq_of_eqOn g hg)
  refine ⟨transportChart g.symm φ, σ, ?_, isAdaptedChart_transportChart g.symm hge hφ⟩
  rw [transportChart_source]
  refine ⟨hyg, ?_⟩
  change g y ∈ φ.source
  rwa [← hg hyg]

private theorem adapted_of_open_inter {Y U : Set N} (ho : IsOpen U)
    (h : HasAdaptedCharts ψ (Y ∩ U) c) {y : N} (hy : y ∈ Y ∩ U) :
    ∃ (φ : OpenPartialHomeomorph N E) (σ : Fin c ↪ Fin n),
      y ∈ φ.source ∧ IsAdaptedChart ψ Y φ σ := by
  obtain ⟨φ, σ, hyφ, hφ⟩ := h y hy
  have h' := hφ.restrOpen' U ho
  refine ⟨φ.restrOpen U ho, σ, ⟨hyφ, hy.2⟩, h'.1, fun z hz => ?_⟩
  rw [← h'.2 z hz]
  exact ⟨fun h => ⟨h, hz.2⟩, fun h => h.1⟩

private theorem fixed_codimension {π : AnalyticMap N M} {Y : Set N} {S U : Set M}
    (hi : π.IsIsoOver U) (ho : IsOpen U) (hS : S ⊆ U) (hs : HasAdaptedCharts ψ S c)
    (hd : Y = closure (π ⁻¹' S)) (hp : Y ∩ π ⁻¹' U = π ⁻¹' S)
    {k : ℕ} {ψ' : E ≃L[ℂ] (Fin k → ℂ)}
    (ha : ∀ x ∈ Y, ∃ (b : ℕ) (φ : OpenPartialHomeomorph N E) (σ : Fin b ↪ Fin k),
      x ∈ φ.source ∧ IsAdaptedChart ψ' Y φ σ) : IsClosedSubmanifold ψ Y c := by
  have hpo : IsOpen (π ⁻¹' U) := ho.preimage π.contMDiff.continuous
  have hpa : HasAdaptedCharts ψ (Y ∩ π ⁻¹' U) c := by
    rw [hp]
    exact pullback_adapted hi hS hs
  refine ⟨by rw [hd]; exact isClosed_closure, ?_⟩
  intro x hx
  obtain ⟨b, φ, σ, hxφ, hφ⟩ := ha x hx
  obtain ⟨e, τ, her, he, _⟩ := hφ.exists_congr_chart ψ
  have hxe : x ∈ e.source := by rwa [her]
  have hxc : x ∈ closure (Y ∩ π ⁻¹' U) := by rwa [hp, ← hd]
  obtain ⟨y, hye, hy⟩ := mem_closure_iff.mp hxc e.source e.open_source hxe
  obtain ⟨f, ι, hyf, hf⟩ := adapted_of_open_inter hpo hpa hy
  have hdim := he.sub_codim_eq_of_mem hf hy.1 hye hyf
  have hb : b ≤ n := by simpa using Fintype.card_le_of_embedding τ
  have hc : c ≤ n := by simpa using Fintype.card_le_of_embedding ι
  have hbc : b = c := by omega
  subst b
  exact ⟨e, τ, hxe, he⟩

/-- Li §3.2, smooth embedded model of the closure. The strict transform
has the same codimension as the given punctured family and has dense
punctured locus. -/
theorem exists_smooth_embedded_succession (ψ : E ≃L[ℂ] (Fin n → ℂ))
    (J F : AnalyticManifold.IdealSheaf M) (hreg : J.support \ F.support ⊆ J.regularLocus)
    (had : HasAdaptedCharts ψ (J.support \ F.support) c) :
    ∃ (A : AnalyticManifold.ExtensionCompatibleFamily M) (Y : Set A.space),
      let π := A.map
      IsProperMap π ∧ π.IsIsoOver F.supportᶜ ∧
      Y = closure (π ⁻¹' (J.support \ F.support)) ∧
      Y \ π ⁻¹' F.support = π ⁻¹' (J.support \ F.support) ∧
      π '' Y = closure (J.support \ F.support) ∧
      IsClosedSubmanifold ψ Y c := by
  obtain ⟨A, Y, hp, hi, hd, hu, hr, _, _, hY⟩ := exists_embedded_succession ψ J F hreg
  exact ⟨A, Y, hp, hi, hd, hu, hr, fixed_codimension (S := J.support \ F.support) hi F.isOpen_compl_support
    (fun _ h => h.2) had hd hu hY⟩

/-- The proper map and its smooth strict transform alone. -/
theorem exists_smooth_embedded_model (ψ : E ≃L[ℂ] (Fin n → ℂ))
    (J F : AnalyticManifold.IdealSheaf M) (hreg : J.support \ F.support ⊆ J.regularLocus)
    (had : HasAdaptedCharts ψ (J.support \ F.support) c) :
    ∃ (N : AnalyticManifold.{u} ℂ E) (π : AnalyticMap N M) (Y : Set N),
      IsProperMap π ∧ π.IsIsoOver F.supportᶜ ∧
      Y = closure (π ⁻¹' (J.support \ F.support)) ∧
      Y \ π ⁻¹' F.support = π ⁻¹' (J.support \ F.support) ∧
      π '' Y = closure (J.support \ F.support) ∧
      IsClosedSubmanifold ψ Y c := by
  obtain ⟨A,Y,h⟩ := exists_smooth_embedded_succession ψ J F hreg had
  exact ⟨A.space,A.map,Y,h⟩

end UniformSkoda.Reduction
