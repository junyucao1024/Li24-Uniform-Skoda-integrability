module

public import UniformSkoda.BoxSkoda
public import UniformSkoda.LocalL1

/-!
# Mean absolute value on a single logarithmic box

Li §2.4, Lemma 2.6. A high point in the central box controls the
integral of the absolute value by the fixed-domain ball-chain argument.
The common domain for the translated potentials has a face controlling
the sum of the independent real parts. This guarantees that the dependent
coordinate stays inside the chart. No exponential estimate is used here.
-/

public section
noncomputable section

open Set Metric MeasureTheory PshLines
open scoped ENNReal

namespace UniformSkoda.Integration

variable {p q : ℕ}

private def periodDomain (p q : ℕ) : Set (LogSpace p q) :=
  {z | (∀ j, -2 < (z.1 j).re) ∧ (∑ j, (z.1 j).re) < (p : ℝ) + 2 ∧ ‖z.2‖ < 1}

private theorem isOpen_periodDomain (p q : ℕ) : IsOpen (periodDomain p q) := by
  rw [periodDomain, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_and]
  exact (isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))

private theorem convex_periodDomain (p q : ℕ) : Convex ℝ (periodDomain p q) := by
  intro z hz w hw a b ha hb hab
  refine ⟨fun j => ?_, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      Complex.add_re, Complex.smul_re]
    exact (convex_Ioi (-2 : ℝ)) (hz.1 j) (hw.1 j) ha hb hab
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Complex.add_re,
      Complex.smul_re, Finset.sum_add_distrib, ← Finset.smul_sum]
    exact (convex_Iio ((p : ℝ) + 2)) hz.2.1 hw.2.1 ha hb hab
  · have h := convex_ball (0 : Fin q → ℂ) 1
      (x := z.2) (by simpa only [mem_ball, dist_zero_right] using hz.2.2)
      (y := w.2) (by simpa only [mem_ball, dist_zero_right] using hw.2.2) ha hb hab
    simpa only [mem_ball, dist_zero_right, Prod.snd_add, Prod.smul_snd] using h

private theorem logBox_subset_periodDomain (p q : ℕ) : logBox p q ⊆ periodDomain p q := by
  intro z hz
  refine ⟨fun j => ?_, ?_, hz.2.trans_lt (by norm_num)⟩
  · linarith [(abs_le.mp (hz.1 j).1).1]
  · have h := Finset.sum_le_card_nsmul Finset.univ (fun j => (z.1 j).re) 1
      (fun j _ => (abs_le.mp (hz.1 j).1).2)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    linarith

private theorem periodDomain_to_tube {T : ℝ} {r : Fin p → ℝ}
    (hr : ∀ i, (p : ℝ) + 2 ≤ depth T r i) {z : LogSpace p q} (hz : z ∈ periodDomain p q) :
    shift q r + z ∈ tube p q T := by
  refine ⟨fun i => ?_, by simpa [shift] using hz.2.2⟩
  cases i with
  | some j =>
    have hj : (p : ℝ) + 2 ≤ r j := hr (some j)
    simp only [depth_some, radial, shift, Prod.fst_add, Pi.add_apply, Complex.add_re,
      Complex.ofReal_re]
    linarith [hz.1 j, Nat.cast_nonneg (α := ℝ) p]
  | none =>
    have hj : (p : ℝ) + 2 ≤ T - ∑ j, r j := hr none
    simp only [depth_none, radial, shift, Prod.fst_add, Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, Finset.sum_add_distrib]
    linarith [hz.2.1]

private theorem abs_le_corrected {b P : ℝ} (hb : |b| ≤ P) (v : EReal) :
    v.abs ≤ (v + (b : EReal)).abs + ENNReal.ofReal P := by
  induction v with
  | bot => simp
  | top => simp
  | coe x =>
    rw [← EReal.coe_add, EReal.abs_def, EReal.abs_def,
      ← ENNReal.ofReal_add (abs_nonneg _) ((abs_nonneg _).trans hb)]
    exact ENNReal.ofReal_le_ofReal
      ((show |x| ≤ |x + b| + |b| by simpa using abs_sub (x + b) b).trans
        (add_le_add_right hb _))

/-- A high point anywhere in this period box suffices for the local
ball-chain estimate. In particular the point need not have the exact
barycentric radii. -/
theorem box_l1_from_box (p q : ℕ) {P : ℝ} (hP : 0 ≤ P) (H : ℝ) :
    ∃ A : ℝ, 0 < A ∧
      ∀ T L : ℝ, 1 ≤ L → ∀ u : LogSpace p q → EReal,
        TubePsh T L P u →
        ∀ r, (∀ i, (p : ℝ) + 2 ≤ depth T r i) →
          (∃ z ∈ logBox p q, ((-H : ℝ) : EReal) ≤ u (shift q r + z)) →
          (∫⁻ z in logBox p q, (u (shift q r + z)).abs) ≤ ENNReal.ofReal A := by
  let := logSpace_haar p q
  have hk := isCompact_logBox p q
  have hs := logBox_subset_periodDomain p q
  obtain ⟨B, hBf, hB⟩ := psh_uniform_l1 volume (isOpen_periodDomain p q)
    (convex_periodDomain p q).isPreconnected hk hs hk hs hP (H + P)
  let C := B + ENNReal.ofReal P * volume (logBox p q)
  have hf : C ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨hBf, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.measure_lt_top.ne⟩
  refine ⟨C.toReal + 1, by positivity, ?_⟩
  rintro T L hL u ⟨hn, φ, hφ, hv⟩ r hr hpoint
  let ψ := fun z => φ (shift q r + z) / L
  let v := fun z => u (shift q r + z) + (ψ z : EReal)
  have hp : PlurisubharmonicOn v (periodDomain p q) :=
    (hv.comp_affine (ContinuousLinearMap.id ℂ _) (shift q r)).mono
      fun _ hz => periodDomain_to_tube hr hz
  have hψ (z : LogSpace p q) (hz : z ∈ periodDomain p q) : |ψ z| ≤ P := by
    rw [show ψ z = _ / L from rfl, abs_div, abs_of_pos (zero_lt_one.trans_le hL)]
    exact (div_le_self (abs_nonneg _) hL).trans (hφ _ (periodDomain_to_tube hr hz))
  have hup : ∀ z ∈ periodDomain p q, v z ≤ (P : EReal) := by
    intro z hz
    simpa only [zero_add] using add_le_add (hn _ (periodDomain_to_tube hr hz))
      (EReal.coe_le_coe_iff.mpr (abs_le.mp (hψ z hz)).2)
  have hhigh : ∃ z ∈ logBox p q, ((-(H + P) : ℝ) : EReal) ≤ v z := by
    obtain ⟨w,hw',hwu⟩ := hpoint
    refine ⟨_, hw', ?_⟩
    rw [neg_add, EReal.coe_add]
    exact add_le_add hwu
      (EReal.coe_le_coe_iff.mpr (abs_le.mp (hψ _ (hs hw'))).1)
  calc
    _ ≤ ∫⁻ z in logBox p q, ((v z).abs + ENNReal.ofReal P) :=
      setLIntegral_mono' hk.measurableSet fun z hz => abs_le_corrected (hψ z (hs hz)) _
    _ = (∫⁻ z in logBox p q, (v z).abs) + ENNReal.ofReal P * volume (logBox p q) := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ C := add_le_add (hB v hp hup hhigh) le_rfl
    _ ≤ _ := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hf]
      exact le_add_of_nonneg_right bot_le

/-- A single angular period satisfies the uniform L¹ bound already before
Li's Proposition 2.7. The slice point can have arbitrary arguments. -/
theorem box_l1_at (p q : ℕ) {P : ℝ} (hP : 0 ≤ P) (H : ℝ) :
    ∃ A : ℝ, 0 < A ∧
      ∀ T L : ℝ, 1 ≤ L → ∀ u : LogSpace p q → EReal,
        TubePsh T L P u →
        (∀ z, ∃ w, radial w = radial z ∧ w.2 = z.2 ∧ (∀ j, |(w.1 j).im| ≤ Real.pi) ∧
          u w = u z) →
        ∀ r, (∀ i, (p : ℝ) + 2 ≤ depth T r i) → SlicePoint u r (-H) →
          (∫⁻ z in logBox p q, (u (shift q r + z)).abs) ≤ ENNReal.ofReal A := by
  obtain ⟨A,hA,h⟩ := box_l1_from_box p q hP H
  refine ⟨A,hA,?_⟩
  intro T L hL u hu hang r hr hslice
  apply h T L hL u hu r hr
  obtain ⟨z, hz, hzt, hzu⟩ := hslice
  obtain ⟨w, hw, hwt, hwθ, hwu⟩ := hang z
  have hw' : w - shift q r ∈ logBox p q := by
    refine ⟨fun j => ?_, ?_⟩
    · have hre : (w.1 j).re = r j := congrFun (hw.trans hz) j
      simpa [shift, hre] using hwθ j
    · simpa [shift, hwt] using hzt
  exact ⟨_,hw',by rwa [add_sub_cancel,hwu]⟩

/-- If all slices have a high point, apply the same estimate to each. -/
theorem box_l1 (p q : ℕ) {P : ℝ} (hP : 0 ≤ P) (H : ℝ) :
    ∃ A : ℝ, 0 < A ∧
      ∀ T L : ℝ, 1 ≤ L → ∀ u : LogSpace p q → EReal,
        TubePsh T L P u →
        (∀ r, Inside T r → SlicePoint u r (-H)) →
        (∀ z, ∃ w, radial w = radial z ∧ w.2 = z.2 ∧ (∀ j, |(w.1 j).im| ≤ Real.pi) ∧
          u w = u z) →
        ∀ r, (∀ i, (p : ℝ) + 2 ≤ depth T r i) →
          (∫⁻ z in logBox p q, (u (shift q r + z)).abs) ≤ ENNReal.ofReal A := by
  obtain ⟨A, ha, h⟩ := box_l1_at p q hP H
  refine ⟨A, ha, ?_⟩
  intro T L hL u hu hslice hang r hr
  have hi : Inside T r := fun i =>
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) p]) (hr i)
  exact h T L hL u hu hang r hr (hslice r hi)

end UniformSkoda.Integration
