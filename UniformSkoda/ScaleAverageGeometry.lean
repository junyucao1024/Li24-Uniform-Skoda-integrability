module

public import UniformSkoda.Scales

/-!
# Logarithmic volume of a Cartesian scale

Li §§2.4–2.5, Lemma 2.6 and Corollary 2.8. A shift in the real parts
of the logarithms changes the centre radii of the independent annuli.
The full angular period has two boundary faces representing the same
points. The change of variables in `Polar` accounts for these null faces,
so each scale has exactly the mass of its fixed logarithmic box. We use
the Euclidean normalization of the logarithmic volume, whose dimensional
factor cancels in an average.
-/

public section

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace UniformSkoda

variable {p q : ℕ}

/-- Logarithmic volume in the ordinary independent coordinates of a fibre. -/
@[expose] def logMeasure (p q : ℕ) : Measure (LogSpace p q) :=
  volume.withDensity polarDensity

/-- Closed product scale with centre radii `exp (-r j)`, multiplicative
radius `exp 1` and transverse polydisc of radius `1/4`. -/
@[expose] def cartesianScale (q : ℕ) (r : Fin p → ℝ) : Set (LogSpace p q) :=
  {z | (∀ j, Real.exp (-r j - 1) ≤ ‖z.1 j‖ ∧ ‖z.1 j‖ ≤ Real.exp (-r j + 1)) ∧
    ‖z.2‖ ≤ 1 / 4}

theorem measurableSet_cartesianScale (q : ℕ) (r : Fin p → ℝ) :
    MeasurableSet (cartesianScale q r) := by
  rw [cartesianScale, Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter fun i => ?_).inter (measurableSet_le (by fun_prop) measurable_const)
  rw [Set.ofPred_and]
  exact (measurableSet_le measurable_const (by fun_prop)).inter
    (measurableSet_le (by fun_prop) measurable_const)

theorem ne_zero_of_mem_cartesianScale {r : Fin p → ℝ} {z : LogSpace p q}
    (hz : z ∈ cartesianScale q r) (j : Fin p) : z.1 j ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_le (hz.1 j).1)

theorem preimage_cartesianScale_inter_angularBox (q : ℕ) (r : Fin p → ℝ) :
    polarProjection ⁻¹' cartesianScale q r ∩ angularBox p q =
      (fun ζ => shift q r + ζ) '' logBox p q := by
  ext ζ
  constructor
  · rintro ⟨⟨hr, ht⟩, ha⟩
    refine ⟨ζ - shift q r, ⟨fun j => ?_, ?_⟩, add_sub_cancel _ _⟩
    · have h := hr j
      simp only [polarProjection, Complex.norm_exp, Complex.neg_re, Real.exp_le_exp] at h
      simp only [shift, Prod.fst_sub, Pi.sub_apply, Complex.sub_re, Complex.ofReal_re,
        Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ha j⟩
    · simpa [shift, polarProjection] using ht
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨fun j => ?_, ?_⟩, fun j => ?_⟩
    · simp only [polarProjection, shift, Prod.fst_add, Pi.add_apply, Complex.norm_exp,
        Complex.neg_re, Complex.add_re, Complex.ofReal_re, Real.exp_le_exp]
      obtain ⟨h₁, h₂⟩ := abs_le.mp (hw.1 j).1
      constructor <;> linarith
    · simpa [polarProjection, shift] using hw.2
    · simpa [shift] using (hw.1 j).2

/-- The Cartesian annulus product is precisely the image of the shifted
logarithmic box, including the boundary circles. -/
theorem image_logBox_eq_cartesianScale (q : ℕ) (r : Fin p → ℝ) :
    (fun ζ => polarProjection (shift q r + ζ)) '' logBox p q = cartesianScale q r := by
  rw [← Function.comp_def, image_comp, ← preimage_cartesianScale_inter_angularBox]
  refine Subset.antisymm (image_subset_iff.mpr inter_subset_left) ?_
  intro z hz
  let ζ : LogSpace p q := (fun j => -Complex.log (z.1 j), z.2)
  have he : polarProjection ζ = z := by
    apply Prod.ext
    · funext j
      simp [polarProjection, ζ, Complex.exp_log (ne_zero_of_mem_cartesianScale hz j)]
    · rfl
  refine ⟨ζ, ⟨show polarProjection ζ ∈ _ from he.symm ▸ hz, fun j => ?_⟩, he⟩
  simp only [ζ, Complex.neg_im, abs_neg, Complex.log_im]
  exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

/-- The exact integral identity for any single angular period over a
measurable set away from the coordinate axes. The integrand can be
arbitrary, in particular infinite at poles. -/
theorem lintegral_logMeasure_of_preimage {Q K : Set (LogSpace p q)} {r : Fin p → ℝ}
    (hQ : MeasurableSet Q) (hne : ∀ z ∈ Q, ∀ j, z.1 j ≠ 0)
    (hpre : polarProjection ⁻¹' Q ∩ angularBox p q = (fun ζ => shift q r + ζ) '' K)
    (f : LogSpace p q → ℝ≥0∞) :
    (∫⁻ z in Q, f z ∂logMeasure p q) =
      ∫⁻ ζ in K, f (polarProjection (shift q r + ζ)) := by
  let := logSpace_haar p q
  have hfin : ∀ᵐ z ∂(volume.restrict Q), polarDensity z < ⊤ := by
    filter_upwards [ae_restrict_mem hQ] with z hz
    exact ENNReal.prod_lt_top fun j _ => ENNReal.inv_lt_top.mpr
      (pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr
        (norm_pos_iff.mpr (hne z hz j)))))
  rw [logMeasure, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable
    volume measurable_polarDensity f hQ hfin]
  change (∫⁻ z in Q, polarDensity z * f z) = _
  rw [← lintegral_polarProjection_restrict hQ f, hpre]
  exact ((measurePreserving_add_left volume (shift q r)).setLIntegral_comp_emb
    (measurableEmbedding_addLeft _) (fun ζ => f (polarProjection ζ)) K).symm

theorem lintegral_cartesianScale (r : Fin p → ℝ) (f : LogSpace p q → ℝ≥0∞) :
    (∫⁻ z in cartesianScale q r, f z ∂logMeasure p q) =
      ∫⁻ ζ in logBox p q, f (polarProjection (shift q r + ζ)) :=
  lintegral_logMeasure_of_preimage (measurableSet_cartesianScale q r)
    (fun _ hz => ne_zero_of_mem_cartesianScale hz) (preimage_cartesianScale_inter_angularBox q r) f

/-- The logarithmic mass is independent of all the centre radii. -/
theorem logMeasure_cartesianScale (q : ℕ) (r : Fin p → ℝ) :
    logMeasure p q (cartesianScale q r) = volume (logBox p q) := by
  simpa only [setLIntegral_const, one_mul] using
    lintegral_cartesianScale r (fun _ : LogSpace p q => 1)

theorem logBox_volume_pos (p q : ℕ) : 0 < volume (logBox p q) := by
  let := logSpace_haar p q
  refine (measure_ball_pos volume (0 : LogSpace p q) (by norm_num : (0 : ℝ) < 1/4)).trans_le
    (measure_mono ?_)
  intro ζ hζ
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hζ
  refine ⟨fun j => ?_, hζ.2.le⟩
  have hj := (norm_le_pi_norm ζ.1 j).trans_lt hζ.1
  exact ⟨(Complex.abs_re_le_norm _).trans (by linarith),
    (Complex.abs_im_le_norm _).trans (by linarith [Real.two_le_pi])⟩

theorem logBox_volume_lt_top (p q : ℕ) : volume (logBox p q) < ⊤ := by
  let := logSpace_haar p q
  exact (isCompact_logBox p q).measure_lt_top

end UniformSkoda
