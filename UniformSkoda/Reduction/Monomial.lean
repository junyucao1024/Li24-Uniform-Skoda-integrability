module

public import UniformSkoda.Reduction.Smooth
public import UniformSkoda.Reduction.Principal
public import UniformSkoda.Reduction.Inverse
public import UniformSkoda.Reduction.Centered

/-!
# A proper analytic model with monomial central fibre

Starting with an analytic ideal of equations in an ambient complex
manifold, assume that away from the zero fibre it defines a smooth subspace
of fixed codimension. Saturate, resolve the embedding, then principalize the
base function on the smooth strict transform. The resulting proper map is
biholomorphic over the punctured locus and has centred monomial charts. No
hypothesis about a resolution, its dimension or its monomial charts occurs
in the input.
-/

public section

open Manifold Set Filter Metric
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Reduction

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n c : ℕ} {M : AnalyticManifold.{u} ℂ E} {t : M → ℂ}

/-- The smooth strict transform, with a proper analytic map to the ambient
manifold. Its punctured locus is dense, and the inverse on that locus is
locally the restriction of a holomorphic map on the ambient space. -/
theorem exists_smooth_factorization (ψ : E ≃L[ℂ] (Fin n → ℂ))
    (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) (J : AnalyticManifold.IdealSheaf M)
    (hreg : J.support \ {x | t x = 0} ⊆ J.regularLocus)
    (had : HasAdaptedCharts ψ (J.support \ {x | t x = 0}) c) :
    ∃ (A : AnalyticManifold.ExtensionCompatibleFamily M) (Y : Set A.space)
        (hY : IsClosedSubmanifold ψ Y c),
      IsProperMap A.map ∧
      let X := hY.toAnalyticManifold
      let f : X → M := A.map ∘ hY.inclusionMap
      ContMDiff 𝓘(ℂ, Fin (n - c) → ℂ) 𝓘(ℂ, E) ω f ∧ IsProperMap f ∧
      range f = closure (J.support \ {x | t x = 0}) ∧
      Dense {y | t (f y) ≠ 0} ∧
      BijOn f {y | t (f y) ≠ 0} (J.support \ {x | t x = 0}) ∧
      ∀ y, t (f y) ≠ 0 → HasAnalyticLeftInverseAt (Fin (n - c) → ℂ) E f y := by
  obtain ⟨F, hF, _⟩ := exists_function_ideal ht
  rw [← hF] at hreg had
  obtain ⟨A, Y, hp, hi, hd, hu, hr, hY⟩ := exists_smooth_embedded_succession ψ J F hreg had
  let N := A.space
  let π := A.map
  rw [hF] at hi hd hu hr
  let f : hY.toAnalyticManifold → M := π ∘ hY.inclusionMap
  refine ⟨A, Y, hY, hp, π.contMDiff.comp hY.inclusionMap.contMDiff,
    hp.comp hY.isClosed.isProperMap_subtypeVal, ?_, ?_, ?_, ?_⟩
  · change range (π ∘ (Subtype.val : Y → N)) = _
    rw [Set.range_comp, Subtype.range_val, hr]
  · intro y
    change (y : Y) ∈ closure {z : Y | t (π z) ≠ 0}
    apply (closure_subtype (x := (y : Y)) (s := {z : Y | t (π z) ≠ 0})).mpr
    have hsub : (Subtype.val : Y → N) '' {z : Y | t (π z) ≠ 0} =
        π ⁻¹' (J.support \ {x | t x = 0}) := by
      rw [← hu]
      exact Set.Subset.antisymm (by rintro _ ⟨z, h, rfl⟩; exact ⟨z.property, h⟩)
        (fun z h => ⟨⟨z, h.1⟩, h.2, rfl⟩)
    rw [hsub, ← hd]
    exact y.property
  · refine ⟨?_, ?_, ?_⟩
    · intro y hy
      have h : y.val ∈ Y \ π ⁻¹' {x | t x = 0} := ⟨y.property, hy⟩
      rwa [hu] at h
    · intro y hy z hz he
      have hy' : y.val ∈ π ⁻¹' {x | t x = 0}ᶜ := hy
      have hz' : z.val ∈ π ⁻¹' {x | t x = 0}ᶜ := hz
      exact Subtype.ext (hi.2.injOn hy' hz' he)
    · intro x hx
      obtain ⟨z, hz, he⟩ := hi.2.surjOn hx.2
      have hm : z ∈ π ⁻¹' (J.support \ {x | t x = 0}) := by rwa [mem_preimage, he]
      rw [← hu] at hm
      exact ⟨⟨z, hm.1⟩, hz, he⟩
  · intro y hy
    have hπ := HasAnalyticLeftInverseAt.of_localDiffeomorph (hi.1 ⟨y.val, hy⟩)
    exact hπ.comp (f := hY.inclusionMap) (x := y) (analyticLeftInverseAt_inclusion hY y)
      hY.inclusionMap.contMDiff.continuous.continuousAt

/-- Retain the map on the strict transform. -/
theorem exists_smooth_model (ψ : E ≃L[ℂ] (Fin n → ℂ))
    (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) (J : AnalyticManifold.IdealSheaf M)
    (hreg : J.support \ {x | t x = 0} ⊆ J.regularLocus)
    (had : HasAdaptedCharts ψ (J.support \ {x | t x = 0}) c) :
    ∃ (X : AnalyticManifold.{u} ℂ (Fin (n - c) → ℂ)) (f : X → M),
      ContMDiff 𝓘(ℂ, Fin (n - c) → ℂ) 𝓘(ℂ, E) ω f ∧ IsProperMap f ∧
      range f = closure (J.support \ {x | t x = 0}) ∧
      Dense {y | t (f y) ≠ 0} ∧
      BijOn f {y | t (f y) ≠ 0} (J.support \ {x | t x = 0}) ∧
      ∀ y, t (f y) ≠ 0 → HasAnalyticLeftInverseAt (Fin (n - c) → ℂ) E f y := by
  obtain ⟨A,Y,hY,_,hf⟩ := exists_smooth_factorization ψ ht J hreg had
  exact ⟨hY.toAnalyticManifold,A.map ∘ hY.inclusionMap,hf⟩

/-- Li §3.2, analytic modification with the multiplicities of the central
fibre retained. The exponent vector and the nonzero coefficient are fixed
before the nearby fibre is chosen. The inverse on the punctured locus is
holomorphic, expressed by ambient analytic extensions at every point. -/
theorem exists_monomial_model (ψ : E ≃L[ℂ] (Fin n → ℂ))
    (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) (J : AnalyticManifold.IdealSheaf M)
    (hreg : J.support \ {x | t x = 0} ⊆ J.regularLocus)
    (had : HasAdaptedCharts ψ (J.support \ {x | t x = 0}) c) :
    ∃ (X : AnalyticManifold.{u} ℂ (Fin (n - c) → ℂ)) (f : X → M),
      ContMDiff 𝓘(ℂ, Fin (n - c) → ℂ) 𝓘(ℂ, E) ω f ∧ IsProperMap f ∧
      range f = closure (J.support \ {x | t x = 0}) ∧
      BijOn f {y | t (f y) ≠ 0} (J.support \ {x | t x = 0}) ∧
      (∀ y, t (f y) ≠ 0 → ∃ g : M → X, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin (n - c) → ℂ) ω g (f y) ∧
        ∀ᶠ z in 𝓝 (f y), ∀ w, f w = z → g z = w) ∧
      ∀ x, t (f x) = 0 → ∃ p q : ℕ, p + q + 1 = n - c ∧
        ∃ e : OpenPartialHomeomorph X (Ambient p q), x ∈ e.source ∧ e x = 0 ∧
          e.target = ball 0 1 ∧
          ContMDiffOn 𝓘(ℂ, Fin (n - c) → ℂ) 𝓘(ℂ, Ambient p q) ω e e.source ∧
          ContMDiffOn 𝓘(ℂ, Ambient p q) 𝓘(ℂ, Fin (n - c) → ℂ) ω e.symm e.target ∧
          ∃ (a : ℂ) (m : Option (Fin p) → ℕ), a ≠ 0 ∧ (∀ i, 0 < m i) ∧
            ∀ z ∈ ball (0 : Ambient p q) 1, t (f (e.symm z)) = a * ∏ i, z.1 i ^ m i := by
  obtain ⟨Y, g, hg, hp, hr, hd, hb, hinv⟩ := exists_smooth_model ψ ht J hreg had
  let ψ' := ContinuousLinearEquiv.refl ℂ (Fin (n - c) → ℂ)
  obtain ⟨X, π, hπ, hs, hi, hchart⟩ :=
    exists_proper_monomialization ψ' (ht.comp hg) hd
  let f : X → M := g ∘ π
  have hbij : BijOn f {y | t (f y) ≠ 0} (J.support \ {x | t x = 0}) := hb.comp hi.2
  refine ⟨X, f, hg.comp π.contMDiff, hp.comp hπ, ?_, hbij, ?_, ?_⟩
  · rw [show f = g ∘ π from rfl, range_comp, hs.range_eq, image_univ, hr]
  · intro y hy
    have hπy := HasAnalyticLeftInverseAt.of_localDiffeomorph (hi.1 ⟨y, hy⟩)
    have hfi := (hinv (π y) hy).comp hπy π.contMDiff.continuous.continuousAt
    refine hfi.inverse_near_image (hp.comp hπ) fun w hw => hbij.injOn ?_ hy hw
    change t (f w) ≠ 0
    change f w = f y at hw
    rwa [hw]
  · intro x hx
    obtain ⟨e, he, hex, β, u, hu, hu0, heq⟩ := hchart x
    exact centered_monomial_chart (t := t ∘ f) ψ' e he hex hx β u hu hu0 heq

end UniformSkoda.Reduction
