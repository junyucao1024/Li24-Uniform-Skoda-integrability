module

public import UniformSkoda.MongeAmpere.Determinant
public import UniformSkoda.MongeAmpere.LogUnit
public import CalabiYau.Geometry.Kahler.Ricci

/-!
# Vanishing of Ricci curvature for the probability in (2)

On a graph, the logarithm of the determinant differs from twice the
logarithm of the modulus of a holomorphic unit by a constant.
-/

public section
noncomputable section

open MeasureTheory Set Filter ContinuousAlternatingMap
open scoped Topology ENNReal ContDiff Manifold

namespace UniformSkoda.MongeAmpere

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : OpenPartialHomeomorph M (Space n)} {μ : Measure M}

theorem CanonicalDensity.smul (h : CanonicalDensity e μ) {a : ℝ≥0∞}
    (hp : 0 < a) (hf : a ≠ ⊤) : CanonicalDensity e (a • μ) := by
  obtain ⟨c, hc, g, hg, he⟩ := h
  have ha := ENNReal.toReal_pos hp.ne' hf
  have hd := he.smul ha.le
  rw [ENNReal.ofReal_toReal hf] at hd
  exact ⟨_, mul_pos ha hc, g, hg, hd.congr (fun _ _ => (mul_assoc _ _ _).symm)⟩

variable [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
  [CompactSpace M] [T2Space M]

local notation "χ" => chartAt (Space n)

/-- Recover pointwise metric coefficients from a Borel density,
including at prescribed points of measure zero. -/
theorem CanonicalDensity.metric_unit {Ω : KahlerForm n M} {x : M}
    (h : CanonicalDensity (χ x) Ω.volume) :
    ∃ c : ℝ, 0 < c ∧ ∃ g : Space n → ℂ,
      (∀ z ∈ (χ x).target, AnalyticAt ℂ g z ∧ g z ≠ 0) ∧
      ∀ z ∈ (χ x).target, (Ω.metricInChart x z).det.re = c * ‖g z‖ ^ 2 := by
  obtain ⟨c, hc, g, hg, he⟩ := h
  have hd := (volume_inChart Ω x).eqOn he (volume_smooth Ω x).continuousOn
    (continuousOn_const.mul ((show ContinuousOn g (χ x).target from fun z hz =>
      (hg z hz).1.continuousAt.continuousWithinAt).norm.pow 2))
    (volume_pos Ω x) (fun z hz => mul_pos hc (pow_pos (norm_pos_iff.mpr (hg z hz).2) _))
  refine ⟨c / 2 ^ n, by positivity, g, hg, ?_⟩
  intro w hw
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]
  exact hd hw

/-- Ricci-flatness follows from the Borel volume identity alone. -/
theorem ricciFlat_of_canonical (Ω : KahlerForm n M)
    (h : ∀ x, CanonicalDensity (χ x) Ω.volume) : Ω.IsRicciFlat := by
  funext x
  obtain ⟨c, hc, g, hg, hd⟩ := (h x).metric_unit
  let b := Real.log c
  have hz := (χ x).map_source (mem_chart_source (Space n) x)
  have heq : Ω.logDetInChart x =ᶠ[𝓝 ((χ x) x)] fun w =>
      b + (Real.log ‖g w‖ + Real.log ‖g w‖) := by
    filter_upwards [(χ x).open_target.mem_nhds hz] with w hw
    have hn := norm_ne_zero_iff.mpr (hg w hw).2
    have H : RCLike.re (Ω.metricInChart x w).det = c * ‖g w‖ ^ 2 := hd w hw
    rw [KahlerForm.logDetInChart, H, Real.log_mul (by positivity) (pow_ne_zero _ hn),
      Real.log_pow, Nat.cast_ofNat, two_mul]
  change -ddbar (Ω.logDetInChart x) ((χ x) x) = 0
  rw [ddbar_congr heq, unit_ddbar b (hg _ hz).1 (hg _ hz).2, neg_zero]

theorem ricciFlat_of_solves {Ω : KahlerForm n M} {φ : M → ℝ}
    (h : ∀ x, CanonicalDensity (χ x) μ) (hs : Kolodziej.Solves Ω μ φ) :
    (Ω.perturb φ hs.isPotential).IsRicciFlat := by
  obtain ⟨p, -⟩ := hs.1.1
  have : Nonempty M := ⟨p⟩
  apply ricciFlat_of_canonical
  intro x
  rw [hs.volume_eq]
  exact (h x).smul (isOpen_univ.measure_pos Ω.volume univ_nonempty) (measure_ne_top _ _)

end UniformSkoda.MongeAmpere
