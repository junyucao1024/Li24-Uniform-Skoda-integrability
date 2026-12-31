module

public import UniformSkoda.MongeAmpere.ChartDensity
public import UniformSkoda.MongeAmpere.Corrected
public import UniformSkoda.Kolodziej.Solution

/-!
# Existence on a fibre from a coordinate volume formula

The density in Li (2) is a positive constant times the squared norm
of a nowhere-zero holomorphic function. Divide by the local metric
determinant, then glue these ratios. Every use of Yau's theorem is
on one compact manifold.
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff Manifold

namespace UniformSkoda.MongeAmpere

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M]

/-- Local volume expression in holomorphic coordinates, allowing a
constant multiplier from the global normalization of the measure. -/
@[expose] def CanonicalDensity (e : OpenPartialHomeomorph M (Space n)) (μ : Measure M) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ g : Space n → ℂ,
    (∀ z ∈ e.target, AnalyticAt ℂ g z ∧ g z ≠ 0) ∧ InChart e μ (fun z => c * ‖g z‖ ^ 2)

variable [BorelSpace M] [ChartedSpace (Space n) M]
  [IsManifold 𝓘(ℂ, Space n) ω M] {μ : Measure M}

local notation "χ" => chartAt (Space n)
local notation "ξ" => extChartAt 𝓘(ℝ, Space n)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℂ, Space n) ω M] in
theorem target_eq (x : M) : (ξ x).target = (χ x).target := by
  simp

omit [MeasurableSpace M] [BorelSpace M] in
theorem volume_smooth (Ω : KahlerForm n M) (x : M) :
    ContDiffOn ℝ ∞ (Ω.volumeDensityInChart x) (χ x).target := by
  rw [← target_eq]
  have hentry := Ω.contDiffOn_metricInChart x
  have hdet : ContDiffOn ℝ ∞ (fun z => (Ω.metricInChart x z).det) (ξ x).target := by
    simp_rw [Matrix.det_apply]
    fun_prop (disch := assumption)
  exact contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn hdet)

omit [MeasurableSpace M] [BorelSpace M] in
theorem volume_pos (Ω : KahlerForm n M) (x : M) :
    ∀ z ∈ (χ x).target, 0 < Ω.volumeDensityInChart x z := by
  rw [← target_eq]
  exact fun _ hz => Ω.volumeDensityInChart_pos x hz

variable [T2Space M] [CompactSpace M]

theorem volume_inChart (Ω : KahlerForm n M) (x : M) :
    InChart (χ x) Ω.volume (Ω.volumeDensityInChart x) :=
  fun _ hs hS => Ω.volume_apply_of_subset_source x hs hS

theorem smooth_density (Ω : KahlerForm n M) {ρ : M → Space n → ℝ}
    (hd : ∀ x, ContDiffOn ℝ ∞ (ρ x) (χ x).target)
    (hp : ∀ x z, z ∈ (χ x).target → 0 < ρ x z)
    (hf : ∀ x, InChart (χ x) μ (ρ x)) :
    ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ F ∧
      (∀ x, 0 < F x) ∧ μ = Ω.volume.withDensity (fun x => ENNReal.ofReal (F x)) ∧
      ∀ x, EqOn (F ∘ (χ x).symm) (ρ x / Ω.volumeDensityInChart x) (χ x).target := by
  obtain ⟨F, he, hpos, heq⟩ := glue (mem_chart_source (Space n) (M := M)) fun x =>
    (hf x).ratio (volume_inChart Ω x) (hd x).continuousOn (volume_smooth Ω x).continuousOn
      (hp x) (volume_pos Ω x)
  have hx (x : M) : EqOn (F ∘ (χ x).symm) (ρ x / Ω.volumeDensityInChart x) (χ x).target := by
    intro z hz
    simpa only [Function.comp_apply, (χ x).right_inv hz] using he x ((χ x).map_target hz)
  refine ⟨F, ?_, hpos, heq, hx⟩
  intro x
  rw [smoothAt_iff]
  have hs := ((hd x).div (volume_smooth Ω x) fun z hz => (volume_pos Ω x z hz).ne')
  have ht := (χ x).open_target.mem_nhds ((χ x).map_source (mem_chart_source _ x))
  exact (hs.contDiffAt ht).congr_of_eventuallyEq ((hx x).eventuallyEq_of_mem ht)

variable [ConnectedSpace M]

theorem solve_canonical (Ω : KahlerForm n M) (μ : Measure M) [IsProbabilityMeasure μ]
    (h : ∀ x, CanonicalDensity (χ x) μ) : ∃! φ, Kolodziej.Solves Ω μ φ := by
  choose c hc g hg he using h
  have hs (x) : ContDiffOn ℝ ∞ (fun z => c x * ‖g x z‖ ^ 2) (χ x).target := by
    intro z hz
    have ha : ContDiffAt ℂ ∞ (g x) z := (hg x z hz).1.contDiffAt
    exact (contDiffAt_const.mul ((ha.restrict_scalars ℝ).norm_sq ℂ)).contDiffWithinAt
  have hp (x z) (hz : z ∈ (χ x).target) : 0 < c x * ‖g x z‖ ^ 2 :=
    mul_pos (hc x) (pow_pos (norm_pos_iff.mpr (hg x z hz).2) _)
  obtain ⟨f, hd, hp', hμ, -⟩ := smooth_density Ω hs hp he
  exact Kolodziej.solve_density Ω μ hd hp' hμ

end UniformSkoda.MongeAmpere
