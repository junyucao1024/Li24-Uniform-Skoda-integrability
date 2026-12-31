module

public import UniformSkoda.Snc.FibreClass

/-!
# A single majorant for all measures of class (4)

On one fibre, impose (4) with constant one on each of the fixed
stratum pieces. The largest measure with these restrictions exists:
restriction to a measurable set preserves arbitrary suprema of measures.
This lets us specify the Skoda exponent before the measure, even if the
measure is only given for one parameter. No measurable dependence on
the parameter is needed.
-/

public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace UniformSkoda.Snc.Family

/-- A common upper bound on a measurable piece passes to the supremum
in the lattice of measures. This does not use a pointwise formula for
the supremum on measurable sets. -/
private theorem restrict_sSup_le {Y : Type*} [MeasurableSpace Y] {U : Set Y}
    (hU : MeasurableSet U) {M : Set (Measure Y)} {ν : Measure Y}
    (h : ∀ μ ∈ M, μ.restrict U ≤ ν) : (sSup M).restrict U ≤ ν := by
  have hM : sSup M ≤ ν + (⊤ : Measure Y).restrict Uᶜ := by
    apply sSup_le
    intro μ hμ
    calc
      μ = μ.restrict U + μ.restrict Uᶜ := (Measure.restrict_add_restrict_compl hU).symm
      _ ≤ _ := add_le_add (h μ hμ) (Measure.restrict_mono Subset.rfl le_top)
  have H := Measure.restrict_mono (show U ⊆ U from Subset.rfl) hM
  rw [Measure.restrict_add, Measure.restrict_restrict hU, inter_compl_self,
    Measure.restrict_empty, add_zero] at H
  exact H.trans Measure.restrict_le_self

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] [Fintype I] [MeasurableSpace X]
    {d : ℕ} (S : Family E X I d)

/-- Inequality (4) at a single parameter with a common local constant. -/
@[expose] def ClassAt (ρ : Finset I → ℝ) (s : Finset S.Polydisc) (a : I → ℝ)
    (t : ℂ) (C : ℝ) (μ : Measure (S.fibre t)) : Prop :=
  ∀ P ∈ s, μ.restrict (Subtype.val ⁻¹' P.piece ρ) ≤
    ENNReal.ofReal (C / logLength t ^ S.exponent a) • P.comparison ρ a t

/-- The greatest measure satisfying all the local bounds with constant one. -/
@[expose] def classMajorant (ρ : Finset I → ℝ) (s : Finset S.Polydisc) (a : I → ℝ)
    (t : ℂ) : Measure (S.fibre t) :=
  sSup {μ | S.ClassAt ρ s a t 1 μ}

variable {S} {ρ : Finset I → ℝ} {s : Finset S.Polydisc} {a : I → ℝ} {t : ℂ}

/-- On the finite cover in (4), one local constant and one punctured
neighbourhood work simultaneously on every chart. -/
theorem classBound_iff_eventually {μ : ∀ t : ℂ, Measure (S.fibre t)} :
    S.ClassBound ρ s a μ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.ClassAt ρ s a t C (μ t) := by
  classical
  constructor
  · intro h
    unfold ClassBound at h
    choose! B _ hB using h
    obtain ⟨C, hC⟩ := (s.finite_toSet.image B).bddAbove
    refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [(eventually_all_finset s).mpr hB,
      tendsto_logLength.eventually (eventually_ge_atTop 0)] with t ht hL
    intro P hP
    have hp : B P ≤ max 1 C :=
      (hC (show B P ∈ B '' (s : Set S.Polydisc) from ⟨P, hP, rfl⟩)).trans (le_max_right _ _)
    refine (ht P hP).trans (Measure.le_iff.mpr fun U _ => ?_)
    simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hp (pow_nonneg hL _))) _
  · rintro ⟨C, hC, h⟩ P hP
    exact ⟨C, hC, h.mono fun _ ht => ht P hP⟩

variable [BorelSpace X]

theorem classAt_majorant : S.ClassAt ρ s a t 1 (S.classMajorant ρ s a t) := by
  intro P hP
  apply restrict_sSup_le (measurable_subtypeVal (P.isOpen_piece ρ).measurableSet)
  exact fun _ h => h P hP

theorem isGreatest_classMajorant :
    IsGreatest {μ | S.ClassAt ρ s a t 1 μ} (S.classMajorant ρ s a t) :=
  ⟨classAt_majorant, fun _ h => le_sSup h⟩

theorem classBound_majorant : S.ClassBound ρ s a (S.classMajorant ρ s a) :=
  fun P hP => ⟨1, zero_lt_one, Eventually.of_forall fun _ => classAt_majorant P hP⟩

/-- No losses from the number of pieces or their overlaps occur when
one changes the comparison constant in (4). -/
theorem ClassAt.le_smul_majorant {C : ℝ} {μ : Measure (S.fibre t)}
    (h : S.ClassAt ρ s a t C μ) (hC : 0 < C) :
    μ ≤ ENNReal.ofReal C • S.classMajorant ρ s a t := by
  have hc := (ENNReal.ofReal_pos.mpr hC).ne'
  have h₁ : S.ClassAt ρ s a t 1 ((ENNReal.ofReal C)⁻¹ • μ) := by
    intro P hP
    rw [Measure.restrict_smul]
    refine Measure.le_iff.mpr fun B hB => ?_
    have he : ENNReal.ofReal (C / logLength t ^ S.exponent a) =
        ENNReal.ofReal C * ENNReal.ofReal (1 / logLength t ^ S.exponent a) := by
      simp only [← ENNReal.ofReal_mul hC.le, ← mul_div_assoc, mul_one]
    have hb := Measure.le_iff.mp (h P hP) B hB
    rw [he, smul_apply, smul_eq_mul] at hb
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    refine (mul_le_mul_right hb _).trans ?_
    rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_mul]
  have hle : (ENNReal.ofReal C)⁻¹ • μ ≤ S.classMajorant ρ s a t :=
    isGreatest_classMajorant.2 h₁
  refine Measure.le_iff.mpr fun B hB => ?_
  have hb := Measure.le_iff.mp hle B hB
  rw [smul_apply, smul_eq_mul] at hb ⊢
  refine le_trans ?_ (mul_le_mul_right hb _)
  rw [← mul_assoc, ENNReal.mul_inv_cancel hc ENNReal.ofReal_ne_top, one_mul]

end UniformSkoda.Snc.Family
