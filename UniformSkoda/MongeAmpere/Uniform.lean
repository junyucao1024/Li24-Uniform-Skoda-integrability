module

public import UniformSkoda.MongeAmpere.Equivalence
public import UniformSkoda.MongeAmpere.Ricci
public import UniformSkoda.MongeAmpere.Realization

/-!
# Li §3.3, from Skoda bounds to uniform estimates on the fibres

Fix the constant before choosing the manifold or the measure. For
each fibre we construct an atlas and the prescribed metric, solve
the equation, check Ricci-flatness, and bound every solution, including
ones defined in other charts.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere


universe u

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [MeasurableSpace M]

/-- The coordinate equation has a unique solution on this fibre.
The same bound works for any choice of reference measure. -/
@[expose] def BoundedSolution (n : ℕ) (j : M → Point d) (m : ℕ) (t : ℂ)
    (μ : Measure M) (C : ℝ) : Prop :=
  (∃! φ, Equation n j m t μ φ) ∧
    ∀ φ, Equation n j m t μ φ → Continuous φ ∧ (∀ x, |φ x| ≤ C) ∧
      ∀ ν : Measure M, eLpNorm φ ⊤ ν ≤ ENNReal.ofReal C

/-- A realization by a Kähler metric in the prescribed class, with
the actual Ricci form and the sup norm as a continuous function. -/
@[expose] def CalabiYauBound (n : ℕ) (j : M → Point d) (m : ℕ) (t : ℂ)
    (μ : Measure M) (C : ℝ) : Prop :=
  BoundedSolution n j m t μ C ∧
  ∃ _h : T2Space M, ∃ _k : CompactSpace M,
  ∃ _c : ChartedSpace (Space n) M, ∃ _i : IsManifold 𝓘(ℂ, Space n) ω M,
    Compatible n j ∧ (∀ x, CanonicalDensity (chartAt (Space n) x) μ) ∧
    ∃ Ω : KahlerForm n M, IsFS j m t Ω ∧ (∃! φ, Kolodziej.Solves Ω μ φ) ∧
      ∀ (φ : M → ℝ) (h : Kolodziej.Solves Ω μ φ),
        (Ω.perturb φ h.isPotential).IsRicciFlat ∧
        ‖(⟨φ, h.isPotential.1.continuous⟩ : C(M, ℝ))‖ ≤ C

/-- The constant has no dependence on the ambient projective space,
the tensor power, the fibre, the atlas or the parameter. -/
theorem uniform (n : ℕ) {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {M : Type u} [TopologicalSpace M] [MeasurableSpace M]
      [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      {j : M → Point d} {m : ℕ} {t : ℂ} {μ : Measure M} [IsProbabilityMeasure μ],
      VolumeAtlas n j μ → Continuous j → 0 < m → 0 < logLength t →
      (∀ [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
        (Ω : KahlerForm n M), Compatible n j → IsFS j m t Ω → Kolodziej.SkodaBound Ω μ α A) →
      CalabiYauBound n j m t μ C := by
  obtain ⟨C, hC, hb⟩ := Original.theorem_3_1.{u} n hα hA
  refine ⟨C, hC, ?_⟩
  intro d M _ _ _ _ _ _ j m t μ _ hv hj hm ht hsk
  obtain ⟨c, i, ha, hd, Ω, hΩ, hs⟩ := hv.realization hj hm ht
  have he := hsk Ω ha hΩ
  refine ⟨⟨unique_solution ha hΩ hs, ?_⟩, inferInstance, inferInstance, c, i, ha, hd,
    Ω, hΩ, hs, ?_⟩
  · intro φ hφ
    have h := hφ.solves ha hΩ
    exact ⟨h.isPotential.1.continuous, (hb Ω μ φ h he).2⟩
  · intro φ h
    exact ⟨ricciFlat_of_solves hd h, (hb Ω μ φ h he).1⟩

end UniformSkoda.MongeAmpere
