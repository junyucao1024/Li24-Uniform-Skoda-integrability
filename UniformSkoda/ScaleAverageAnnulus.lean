module

public import UniformSkoda.ScaleAverageGeometry

/-!
# Open products of annuli at a fixed multiplicative scale

Li §2.4 uses radii comparable to one half and twice the centre radii.
Here the strict inequalities define the full product with transverse
polydisc.
The factor and transverse radius are arbitrary positive fixed choices
with the factor greater than one. For direct comparison with `logBox`
we take the factor at most `exp 1` and the transverse radius at most
`1/4`.
-/

public section

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace UniformSkoda

variable {p q : ℕ} {b ρ : ℝ}

/-- Product of open annuli with radii from the centre radius divided by
`b` to that radius times `b`, and a transverse open polydisc of radius `ρ`. -/
@[expose] def annularScale (q : ℕ) (r : Fin p → ℝ) (b ρ : ℝ) : Set (LogSpace p q) :=
  {z | (∀ j, Real.exp (-r j) / b < ‖z.1 j‖ ∧ ‖z.1 j‖ < b * Real.exp (-r j)) ∧
    ‖z.2‖ < ρ}

/-- The fixed box for the open annuli in one complete angular period. -/
@[expose] def annularLogBox (p q : ℕ) (b ρ : ℝ) : Set (LogSpace p q) :=
  {ζ | (∀ j, |(ζ.1 j).re| < Real.log b ∧ |(ζ.1 j).im| ≤ Real.pi) ∧ ‖ζ.2‖ < ρ}

theorem isOpen_annularScale (q : ℕ) (r : Fin p → ℝ) (b ρ : ℝ) :
    IsOpen (annularScale q r b ρ) := by
  rw [annularScale, Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite fun i => ?_).inter (isOpen_lt (by fun_prop) continuous_const)
  rw [Set.ofPred_and]
  exact (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)

theorem ne_zero_of_mem_annularScale {r : Fin p → ℝ} {z : LogSpace p q}
    (hb : 0 < b) (hz : z ∈ annularScale q r b ρ) (j : Fin p) : z.1 j ≠ 0 :=
  norm_pos_iff.mp ((div_pos (Real.exp_pos _) hb).trans (hz.1 j).1)

theorem mem_annularScale_polarProjection_iff (r : Fin p → ℝ) (hb : 0 < b) (ζ : LogSpace p q) :
    polarProjection ζ ∈ annularScale q r b ρ ↔
      (∀ j, |(ζ.1 j).re - r j| < Real.log b) ∧ ‖ζ.2‖ < ρ := by
  refine and_congr_left' (forall_congr' fun j => ?_)
  have h₁ : Real.exp (-r j) / b = Real.exp (-r j - Real.log b) := by
    rw [Real.exp_sub, Real.exp_log hb]
  have h₂ : b * Real.exp (-r j) = Real.exp (Real.log b + -r j) := by
    rw [Real.exp_add, Real.exp_log hb]
  simp only [polarProjection, h₁, h₂, Complex.norm_exp, Complex.neg_re, Real.exp_lt_exp, abs_lt]
  constructor <;> rintro ⟨ha, hc⟩ <;> constructor <;> linarith

theorem preimage_annularScale_inter_angularBox (q : ℕ) (r : Fin p → ℝ) (hb : 0 < b) (ρ : ℝ) :
    polarProjection ⁻¹' annularScale q r b ρ ∩ angularBox p q =
      (fun ζ => shift q r + ζ) '' annularLogBox p q b ρ := by
  ext ζ
  constructor
  · rintro ⟨hζ, ha⟩
    obtain ⟨hr, ht⟩ := (mem_annularScale_polarProjection_iff r hb ζ).mp hζ
    refine ⟨ζ - shift q r, ⟨fun j => ?_, ?_⟩, add_sub_cancel _ _⟩
    · simpa [shift] using And.intro (hr j) (ha j)
    · simpa [shift] using ht
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(mem_annularScale_polarProjection_iff r hb _).mpr ⟨fun j => ?_, ?_⟩, fun j => ?_⟩
    · simpa [shift] using (hw.1 j).1
    · simpa [shift] using hw.2
    · simpa [shift] using (hw.1 j).2

theorem lintegral_annularScale (r : Fin p → ℝ) (hb : 0 < b) (ρ : ℝ)
    (f : LogSpace p q → ℝ≥0∞) :
    (∫⁻ z in annularScale q r b ρ, f z ∂logMeasure p q) =
      ∫⁻ ζ in annularLogBox p q b ρ, f (polarProjection (shift q r + ζ)) :=
  lintegral_logMeasure_of_preimage (isOpen_annularScale q r b ρ).measurableSet
    (fun _ hz => ne_zero_of_mem_annularScale hb hz)
    (preimage_annularScale_inter_angularBox q r hb ρ) f

theorem logMeasure_annularScale (q : ℕ) (r : Fin p → ℝ) (hb : 0 < b) (ρ : ℝ) :
    logMeasure p q (annularScale q r b ρ) = volume (annularLogBox p q b ρ) := by
  simpa only [setLIntegral_const, one_mul] using
    lintegral_annularScale r hb ρ (fun _ : LogSpace p q => 1)

theorem annularLogBox_volume_pos (p q : ℕ) (hb : 1 < b) (hρ : 0 < ρ) :
    0 < volume (annularLogBox p q b ρ) := by
  let := logSpace_haar p q
  have hδ : 0 < min (Real.log b) (min Real.pi ρ) :=
    lt_min (Real.log_pos hb) (lt_min Real.pi_pos hρ)
  refine (measure_ball_pos volume (0 : LogSpace p q) hδ).trans_le (measure_mono ?_)
  intro ζ hζ
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, lt_min_iff, lt_min_iff, lt_min_iff,
    lt_min_iff] at hζ
  refine ⟨fun j => ?_, hζ.2.2.2⟩
  have hj := norm_le_pi_norm ζ.1 j
  exact ⟨(Complex.abs_re_le_norm _).trans_lt (hj.trans_lt hζ.1.1),
    (Complex.abs_im_le_norm _).trans (hj.trans hζ.1.2.1.le)⟩

theorem annularLogBox_subset_logBox (p q : ℕ) (hb : b ≤ Real.exp 1) (hb' : 0 < b)
    (hρ : ρ ≤ 1 / 4) : annularLogBox p q b ρ ⊆ logBox p q := by
  have hlog := (Real.log_le_iff_le_exp hb').mpr hb
  exact fun _ hz => ⟨fun j => ⟨(hz.1 j).1.le.trans hlog, (hz.1 j).2⟩, hz.2.le.trans hρ⟩

theorem annularScale_subset_cartesianScale (q : ℕ) (r : Fin p → ℝ) (hb : b ≤ Real.exp 1)
    (hb' : 0 < b) (hρ : ρ ≤ 1 / 4) : annularScale q r b ρ ⊆ cartesianScale q r := by
  intro z hz
  refine ⟨fun j => ?_, hz.2.le.trans hρ⟩
  rw [Real.exp_sub, Real.exp_add, mul_comm]
  exact ⟨(div_le_div_of_nonneg_left (Real.exp_pos _).le hb' hb).trans (hz.1 j).1.le,
    (hz.1 j).2.le.trans (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)⟩

end UniformSkoda
