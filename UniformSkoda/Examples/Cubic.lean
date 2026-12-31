module

public import UniformSkoda.Examples.Cubic.Connected
public import UniformSkoda.Examples.Cubic.Form
public import UniformSkoda.Examples.Cubic.Smooth
public import UniformSkoda.Forms.LinearPole
public import UniformSkoda.Tails

/-!
# Li's Theorem 1.3 for the family x³ + y³ = Tz³

The hypotheses have all been verified on the original punctured family.
The resulting probabilities have no atoms. At each support point one
can choose a normalized singular potential with a pole there, and all
its finite lower tails have positive mass with uniform exponential decay.
-/

public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Cubic

/-- Li's theorem for a positive dimensional family, for each fixed
Fubini–Study scaling. Its measure is defined using the algebraic form. -/
theorem estimate (m : ℕ) (hm : 0 < m) : Paper.Estimate Point.chart m volumeForm := by
  let := Point.smooth_line
  exact Paper.theorem_1_3 (n := 1) Point.chart family m hm smooth rank connected volumeForm

/-- At a freely chosen support point, the pole itself has measure zero
and every strict finite sublevel has positive measure. -/
theorem poles :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      let q := Point.chart.away t
      ∃ ν : Measure (ℂ × Projective.Point 3),
        (∀ ν', Paper.VolumeAt Point.chart volumeForm t q ν' ↔ ν' = ν) ∧
        0 < ν univ ∧ ν univ < ⊤ ∧
        let μ := Paper.projectVolume ν
        IsProbabilityMeasure μ ∧ μ (family.fibre q)ᶜ = 0 ∧ NoAtoms μ ∧ μ.support.Nonempty ∧
        ∀ P ∈ μ.support, ∃ u, Normalized (family.fibre q) 1 t u ∧ u P = ⊥ ∧
          μ {x | u x = ⊥} = 0 ∧
          (∫⁻ x in family.fibre q, Skoda.exponentialWeight α (u x) ∂μ) ≤ ENNReal.ofReal C ∧
          ∀ B : ℝ, let V := {x | x ∈ family.fibre q ∧ ⊥ < u x ∧ u x < ((-B : ℝ) : EReal)}
          0 < μ V ∧ μ V ≤ ENNReal.ofReal (C * Real.exp (-(α * B))) := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := estimate 1 one_pos
  refine ⟨min δ 1, α, C, lt_min hδ one_pos, hα, hC, ?_⟩
  intro t ht hsmall q
  obtain ⟨htδ, ht1⟩ := lt_min_iff.mp hsmall
  obtain ⟨hU, q', ν, hq', hν, hp, hf, hprob, hout, hb⟩ := h t ht htδ
  have ht0 := norm_pos_iff.mp ht
  have he : q = q' := (hq' q).mp ((Paper.above_iff Point.chart hU ht0 _).mpr rfl)
  subst q'
  have hK := family.isCompact_fibre Point.chart hU ht0
  have hne := (infinite_fibre q).nontrivial
  have hL : 0 < logLength t := neg_pos.mpr (Real.log_neg ht ht1)
  have hs := hK.measurableSet
  let μ := Paper.projectVolume ν
  have hsing (P : Projective.Point 3) : μ {P} = 0 := by
    obtain ⟨u, hu, hP⟩ := exists_normalized_pole_at hK hne hL P
    exact measure_mono_null (singleton_subset_iff.mpr hP)
      (Tails.pole_null hs hout hα hu.1 (hb _ hu))
  exact ⟨ν, hν, hp, hf, hprob, hout, Tails.noAtoms hsing,
    Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ), fun P hP => by
      obtain ⟨u, hu, hPu⟩ := exists_normalized_pole_at hK hne hL P
      have hn := Tails.pole_null hs hout hα hu.1 (hb _ hu)
      exact ⟨u, hu, hPu, hn, hb _ hu, fun B =>
        ⟨Tails.finite_sublevel_pos hK.isClosed hout hu.1 hn hP hPu (-B),
         Tails.finite_sublevel_le hs hα hu.1 (hb _ hu) B⟩⟩⟩

end UniformSkoda.Examples.Cubic
