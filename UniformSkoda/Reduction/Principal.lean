module

public import Hironaka.Manifold.Resolution.Defs
public import Mathlib.Analysis.Complex.Basic
import Hironaka.Manifold.Germ.StalkMap
import Hironaka.Manifold.IdealSheaf.Pullback
import Hironaka.Manifold.Sheaf.LocalRing
import Hironaka.Manifold.Snc.Monomial
import Hironaka.Resolution.Analytic.Wlo09.FunctorialPrincipalization

/-!
# Monomial form of the projection after proper modification

For a holomorphic function on a smooth complex manifold with dense
nonzero locus, principalize its ideal, then apply the simultaneous
factorization of divisors of the pulled-back ideal in analytic coordinates.
This gives a proper modification, biholomorphic off the zero set. The
exponents in this step can be greater than one.
-/

public section

open Manifold Set Filter TopologicalSpace IsManifold
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Reduction

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n : ℕ} {M : AnalyticManifold.{u} ℂ E} {t : M → ℂ}

/-- The ideal cut out by a holomorphic function, with its support and its
generator on each stalk. No density condition is needed here. -/
theorem exists_function_ideal (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) :
    ∃ I : AnalyticManifold.IdealSheaf M, I.support = {x | t x = 0} ∧
      ∀ x : M, ∃ s : AnalyticManifold.IdealSheaf.stalkRing M x,
        I.stalkIdeal x = Ideal.span {s} ∧
        stalkToGerm 𝓘(ℂ, E) ω M x s = (t : (𝓝 x).Germ ℂ) := by
  let f := sectionOfContMDiffOn t ⊤ ht.contMDiffOn
  let I : AnalyticManifold.IdealSheaf M :=
    IdealSheaf.ofGlobal (structureSheaf ℂ E M) (fun _ : Fin 1 => f)
  have hgen (x : M) : ∃ s : AnalyticManifold.IdealSheaf.stalkRing M x,
      I.stalkIdeal x = Ideal.span {s} ∧
      stalkToGerm 𝓘(ℂ, E) ω M x s = (t : (𝓝 x).Germ ℂ) := by
    refine ⟨_, ?_, stalkToGerm_germ_sectionOfContMDiffOn t ⊤ ht.contMDiffOn trivial⟩
    unfold I
    rw [IdealSheaf.stalkIdeal_ofGlobal, Set.range_const]
  refine ⟨I, ?_, hgen⟩
  ext x
  obtain ⟨s, hs, hst⟩ := hgen x
  rw [IdealSheaf.mem_support, hs, Ne, Ideal.span_singleton_eq_top,
    contMDiffSheafCommRing.isUnit_stalk_iff]
  change ¬ eval ℂ E M x s ≠ 0 ↔ t x = 0
  rw [eval_eq_value, hst, Germ.value_ofFun]
  exact not_not

/-- Density of the complement detects nonzero principal germs. -/
theorem nonzero_of_dense_compl (hd : Dense {x | t x ≠ 0}) (x : M)
    {s : AnalyticManifold.IdealSheaf.stalkRing M x}
    (hs : stalkToGerm 𝓘(ℂ, E) ω M x s = (t : (𝓝 x).Germ ℂ)) : s ≠ 0 := by
  intro h
  rw [h, map_zero, ← Germ.coe_zero, Germ.coe_eq] at hs
  obtain ⟨U, hU, ho, hx⟩ := eventually_nhds_iff.mp hs
  obtain ⟨y, hy, hyU⟩ := hd.exists_mem_open ho ⟨x, hx⟩
  exact hy (hU y hyU).symm

/-- A proper analytic morphism which is an isomorphism over a dense open
set reaches every point. -/
theorem surjective_of_dense_iso {N : AnalyticManifold.{u} ℂ E}
    {π : AnalyticMap N M} {U : Set M} (hp : IsProperMap π)
    (hi : π.IsIsoOver U) (hd : Dense U) : Function.Surjective π := by
  have h : U ⊆ range π := fun x hx => by
    obtain ⟨y, _, hy⟩ := hi.2.surjOn hx
    exact ⟨y, hy⟩
  exact fun x => closure_minimal h hp.isClosedMap.isClosed_range (hd x)

/-- Keep the finite successions over compact sets as well as the
global proper map and the chosen function on every stalk. -/
theorem exists_principal_succession (ψ : E ≃L[ℂ] (Fin n → ℂ))
    (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) (hd : Dense {x | t x ≠ 0}) :
    ∃ (F : AnalyticManifold.ExtensionCompatibleFamily M) (I : AnalyticManifold.IdealSheaf M),
      I.IsLocallyFinitelyPrincipalizedBy F ∧ F.map.IsIsoOver {x | t x ≠ 0} ∧
      ∀ x : M, ∃ s : AnalyticManifold.IdealSheaf.stalkRing M x,
        I.stalkIdeal x = Ideal.span {s} ∧
        stalkToGerm 𝓘(ℂ,E) ω M x s = (t : (𝓝 x).Germ ℂ) := by
  have : FiniteDimensional ℂ E := ψ.symm.toLinearEquiv.finiteDimensional
  obtain ⟨I, hI, hgen⟩ := exists_function_ideal ht
  have hne : I.IsNonzeroEverywhere := by
    intro x
    obtain ⟨s, hs, hst⟩ := hgen x
    rw [hs, Ne, Ideal.span_singleton_eq_bot]
    exact nonzero_of_dense_compl hd x hst
  let T : AnalyticManifold.IdealSheafPair.{u, v} ℂ := ⟨E, M, I, hne⟩
  obtain ⟨P, hP, _⟩ := AnalyticManifold.exists_functorial_principalization.{u, v} ℂ
  let F : AnalyticManifold.ExtensionCompatibleFamily M := P T
  have h := hP T
  have hi : F.map.IsIsoOver {x : M | t x ≠ 0} := by
    have h' : F.map.IsIsoOver I.supportᶜ := h.isIsoOver_compl_support
    rw [hI] at h'
    exact h'
  exact ⟨F,I,h,hi,hgen⟩

/-- Li §3.2, proper monomialization on a smooth model. The map is
surjective and an isomorphism over the entire punctured family. -/
theorem exists_proper_monomialization (ψ : E ≃L[ℂ] (Fin n → ℂ))
    (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) (hd : Dense {x | t x ≠ 0}) :
    ∃ (N : AnalyticManifold.{u} ℂ E) (π : AnalyticMap N M),
      IsProperMap π ∧ Function.Surjective π ∧ π.IsIsoOver {x | t x ≠ 0} ∧
      ∀ x : N, ∃ e : OpenPartialHomeomorph N E, e ∈ maximalAtlas 𝓘(ℂ, E) ω N ∧
        x ∈ e.source ∧ ∃ (β : Fin n → ℕ) (u : N → ℂ),
          ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω u x ∧ u x ≠ 0 ∧
          ∀ᶠ y in 𝓝 x, t (π y) = u y * ∏ j, ψ (e y) j ^ β j := by
  obtain ⟨F,I,h,hi,hgen⟩ := exists_principal_succession ψ ht hd
  refine ⟨F.space, F.map, h.isProperMap, surjective_of_dense_iso h.isProperMap hi hd, hi, ?_⟩
  intro x
  obtain ⟨e, he, hx, hfac⟩ := h.isNormalCrossingsDivisor_pullback.exists_chart_forall_le_span ψ x
  obtain ⟨s, hs, hst⟩ := hgen (F.map x)
  refine ⟨e, he, hx, hfac (germMap F.map F.map.contMDiff x s) (t ∘ F.map) ?_ ?_⟩
  · rw [IdealSheaf.stalkIdeal_pullback, hs, Ideal.map_span, Set.image_singleton]
  · rw [stalkToGerm_germMap, hst, Germ.coe_compTendsto]

end UniformSkoda.Reduction
