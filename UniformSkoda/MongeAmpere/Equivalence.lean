module

public import UniformSkoda.MongeAmpere.PotentialCover
public import UniformSkoda.MongeAmpere.Overlap

/-!
# Equivalence of the two formulations of Li's equation

The projective coordinate test allows the prover to select an arbitrary
adapted chart at each point. The normalized global equation then holds
in *every* compatible complex atlas.
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal ComplexOrder
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere


variable {d n : ℕ} {M : Type*} [TopologicalSpace M]
  {j : M → Point d} {e e' : OpenPartialHomeomorph M (Space n)} {u : M → ℝ}
  {U : Set M} {x : M}

variable [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
  {Ω : KahlerForm n M} {φ : M → ℝ}
local notation "χ" => chartAt (Space n)
local notation "Iℝ" => 𝓘(ℝ, Space n)

variable {m : ℕ} {t : ℂ} {i : Fin d}

theorem IsFS.localMetric (hΩ : IsFS j m t Ω) (hj : Compatible n j)
    (ho : IsOpen U) (hU : U ⊆ (χ x).source) (hi : MapsTo j U (patch i)) :
    LocalMetric Ω x U (weight j m t i) :=
  ⟨ho, hU, fun _ hy => hj.smooth (hi hy) m t, fun _ hy => hΩ _ i (hi hy)⟩

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

theorem Equation.cover (h : Equation n j m t μ φ) (hj : Compatible n j) (hΩ : IsFS j m t Ω) :
    ∃ V : ℝ≥0∞, PotentialCover Ω φ (V • μ) := by
  obtain ⟨V, -, -, hV⟩ := h.2.2
  refine ⟨V, fun x => ?_⟩
  obtain ⟨e, i, U, he, ho, hx, hU, hi, hp, hv⟩ := hV x
  let W := U ∩ (χ x).source
  have hw : W ⊆ U := inter_subset_left
  have hw' : W ⊆ (χ x).source := inter_subset_right
  exact ⟨W, weight j m t i, ⟨hx, mem_chart_source _ _⟩,
    hΩ.localMetric hj (ho.inter (χ x).open_source) hw' (hi.mono_left hw),
    hp.transfer he (hj.2 x) hj.1 hU hw hw',
    hv.transfer he (hj.2 x) hj.1 hU hw hw' hp⟩

variable [T2Space M] [CompactSpace M]

theorem Equation.solves (h : Equation n j m t μ φ) (hj : Compatible n j) (hΩ : IsFS j m t Ω) :
    Kolodziej.Solves Ω μ φ := by
  obtain ⟨V, hv⟩ := h.cover hj hΩ
  exact hv.solves h.1 h.2.1

theorem equation_of_solves (hj : Compatible n j) (hΩ : IsFS j m t Ω)
    (h : Kolodziej.Solves Ω μ φ) : Equation n j m t μ φ := by
  obtain ⟨p, -⟩ := h.1.1
  have : Nonempty M := ⟨p⟩
  refine ⟨h.probability, h.1, Ω.volume univ, isOpen_univ.measure_pos _ univ_nonempty,
    measure_lt_top _ _, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := Projective.cover (j x)
  let U := (χ x).source ∩ j ⁻¹' patch i
  have ho : IsOpen U := (χ x).open_source.inter ((open_patch i).preimage hj.1)
  have hU : U ⊆ (χ x).source := inter_subset_left
  have hm : MapsTo j U (patch i) := fun _ hy => hy.2
  have hg := (hΩ.localMetric hj ho hU hm).perturb h.isPotential
  refine ⟨χ x, i, U, hj.2 x, ho, ⟨mem_chart_source _ _, hi⟩, hU, hm, hg.positive, ?_⟩
  rw [← h.volume_eq]
  exact hg.equation

theorem equation_iff (hj : Compatible n j) (hΩ : IsFS j m t Ω) :
    Equation n j m t μ φ ↔ Kolodziej.Solves Ω μ φ :=
  ⟨fun h => h.solves hj hΩ, equation_of_solves hj hΩ⟩

theorem unique_solution (hj : Compatible n j) (hΩ : IsFS j m t Ω)
    (h : ∃! φ, Kolodziej.Solves Ω μ φ) : ∃! φ, Equation n j m t μ φ := by
  obtain ⟨φ, hφ, hu⟩ := h
  exact ⟨φ, equation_of_solves hj hΩ hφ, fun ψ h => hu ψ (h.solves hj hΩ)⟩

end UniformSkoda.MongeAmpere
