module

public import UniformSkoda.Examples.Cubic
public import UniformSkoda.Examples.Point
public import UniformSkoda.MongeAmpere.Polynomial

/-!
# Examples with a specified algebraic volume

On a point the solution is zero. In positive dimension the plane
cubics have a single normalized smooth solution on every sufficiently
small nonzero fibre. We also identify the probability with the one
tested against singular potentials at arbitrary points of its support.
-/

public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples

namespace Point

/-- The normalization fixes the solution on a point. The statement
tests the full determinant equation even in complex dimension zero. -/
theorem potential_zero :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∃ μ : Measure (family.fibre (chart.away t)),
        μ.map Subtype.val = Measure.dirac pt ∧
        ∀ φ, MongeAmpere.Equation 0 Subtype.val 1 t μ φ ↔ φ = 0 := by
  let := smooth_line
  obtain ⟨δ, _, hδ, -, -, hb⟩ := Paper.theorem_1_4 (n := 0) chart family 1 one_pos
    smooth rank connected volumeForm
  refine ⟨δ, hδ, ?_⟩
  intro t ht htδ
  obtain ⟨_, ν, μ, hv, -, -, -, he, hMA⟩ := hb t ht htδ
  have hdirac : Measure.dirac (t, pt) = ν := (hv _).mp (volumeAt_dirac _ _)
  rw [← hdirac, projectVolume_dirac] at he
  refine ⟨μ, he, ?_⟩
  have hzero (φ) (h : MongeAmpere.Equation 0 Subtype.val 1 t μ φ) : φ = 0 := by
    obtain ⟨p, hp⟩ := h.2.1.1
    exact funext fun x => (congrArg φ (Subtype.ext ((eq_pt x.val).trans (eq_pt p.val).symm))).trans hp
  obtain ⟨ψ, hψ, -⟩ := hMA.1.1
  have hz := hzero ψ hψ
  rw [hz] at hψ
  exact fun φ => ⟨hzero φ, fun h => h.symm ▸ hψ⟩

end Point

namespace Cubic

/-- The cubic family is over the punctured affine line. All its
hypotheses have been proved, including the canonical generator. -/
theorem calabiYau (m : ℕ) (hm : 0 < m) : Paper.Bound Point.chart m volumeForm := by
  let := Point.smooth_line
  exact Paper.theorem_1_4 (n := 1) Point.chart family m hm smooth rank connected volumeForm

/-- The atomless probability of the pole tests is the pushforward of
the measure in the normalized equation. The constants precede both
the point of the base and the potential on the cubic. -/
theorem uniform_solution :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      let q := Point.chart.away t
      ∃ (ν : Measure (ℂ × Projective.Point 3)) (μ : Measure (family.fibre q)),
        (∀ ν', Paper.VolumeAt Point.chart volumeForm t q ν' ↔ ν' = ν) ∧
        NoAtoms (Paper.projectVolume ν) ∧ IsProbabilityMeasure μ ∧
        μ.map Subtype.val = Paper.projectVolume ν ∧
        MongeAmpere.CalabiYauBound 1 Subtype.val 1 t μ C := by
  obtain ⟨δ, C, hδ, -, hC, hb⟩ := calabiYau 1 one_pos
  obtain ⟨ε, _, _, hε, -, -, hp⟩ := poles
  refine ⟨min δ ε, C, lt_min hδ hε, hC, ?_⟩
  intro t ht ht' q
  obtain ⟨htδ, htε⟩ := lt_min_iff.mp ht'
  obtain ⟨-, ν, μ, hv, -, -, hμ, he, hMA⟩ := hb t ht htδ
  obtain ⟨ν', hv', -, -, -, -, hn, -⟩ := hp t ht htε
  have heq := (hv _).mp ((hv' ν').mpr rfl)
  subst ν'
  exact ⟨ν, μ, hv, hn, hμ, he, hMA⟩

end Cubic
end UniformSkoda.Examples
