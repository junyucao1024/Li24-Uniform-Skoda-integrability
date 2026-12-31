module

public import UniformSkoda.PolarWeight
import UniformSkoda.Local

/-!
# Uniform estimates on one logarithmic scale

Li, §§2.4–2.5 (Lemma 2.6 and Corollary 2.8). Translate a full angular
period to one fixed compact box. The real thickening is chosen so that
varying all independent coordinates simultaneously keeps the dependent
coordinate in the tube. A lower bound at one point of the central slice
then gives both integral bounds, even if the original point lies outside
the principal angular period. The constants depend only on the dimensions,
the background correction bound and the slice bound.
-/

public section

noncomputable section

open Set Metric MeasureTheory PshLines
open scoped ENNReal

namespace UniformSkoda

variable {p q : ℕ}

theorem isCompact_logBox (p q : ℕ) : IsCompact (logBox p q) := by
  refine (isCompact_closedBall (0 : LogSpace p q) (1 + Real.pi)).of_isClosed_subset ?_ ?_
  · rw [logBox, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter ?_).inter (isClosed_le (by fun_prop) continuous_const)
    intro i
    rw [Set.ofPred_and]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  · intro z hz
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨?_, hz.2.trans (by linarith [Real.pi_pos])⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1 + Real.pi)).mpr fun i => ?_
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hz.1 i).1 (hz.1 i).2)

private def enlargedBox (p q : ℕ) : Set (LogSpace p q) :=
  {z | (∀ j, |(z.1 j).re| < 1 + 1 / ((p : ℝ) + 1) ∧ |(z.1 j).im| < Real.pi + 1) ∧
    ‖z.2‖ < 1 / 2}

private theorem isOpen_enlargedBox (p q : ℕ) : IsOpen (enlargedBox p q) := by
  rw [enlargedBox, Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite ?_).inter (isOpen_lt (by fun_prop) continuous_const)
  intro i
  rw [Set.ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)

private theorem convex_enlargedBox (p q : ℕ) : Convex ℝ (enlargedBox p q) := by
  intro z hz w hw a b ha hb hab
  have hmix {r s t : ℝ} (hr : |r| < t) (hs : |s| < t) : |a • r + b • s| < t :=
    abs_lt.mpr ((convex_Ioo (-t) t) (abs_lt.mp hr) (abs_lt.mp hs) ha hb hab)
  constructor
  · intro j
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im]
    exact ⟨hmix (hz.1 j).1 (hw.1 j).1, hmix (hz.1 j).2 (hw.1 j).2⟩
  · have h := convex_ball (0 : Fin q → ℂ) (1/2)
      (x := z.2) (by simpa only [mem_ball, dist_zero_right] using hz.2)
      (y := w.2) (by simpa only [mem_ball, dist_zero_right] using hw.2) ha hb hab
    simpa only [mem_ball, dist_zero_right, Prod.snd_add, Prod.smul_snd] using h

private theorem logBox_subset_enlargedBox (p q : ℕ) : logBox p q ⊆ enlargedBox p q := by
  intro z hz
  refine ⟨fun j => ⟨(hz.1 j).1.trans_lt ?_, (hz.1 j).2.trans_lt ?_⟩, hz.2.trans_lt (by norm_num)⟩
  · exact lt_add_of_pos_right _ (by positivity)
  · exact lt_add_of_pos_right _ zero_lt_one

private theorem shift_enlargedBox_mem_tube {T : ℝ} {r : Fin p → ℝ}
    (hr : ∀ i, (p : ℝ) + 2 ≤ depth T r i) {z : LogSpace p q} (hz : z ∈ enlargedBox p q) :
    shift q r + z ∈ tube p q T := by
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp' : 0 < (p : ℝ) + 1 := by positivity
  refine ⟨fun i => ?_, ?_⟩
  · cases i with
    | some j =>
      have hj : (p : ℝ) + 2 ≤ r j := hr (some j)
      have hδ : 1 / ((p : ℝ) + 1) ≤ 1 := div_le_self zero_le_one (by linarith)
      simp only [depth_some, radial, shift, Prod.fst_add, Pi.add_apply, Complex.add_re,
        Complex.ofReal_re]
      linarith [(abs_lt.mp (hz.1 j).1).1]
    | none =>
      have h₀ : (p : ℝ) + 2 ≤ T - ∑ j, r j := hr none
      have hsum := Finset.sum_le_card_nsmul Finset.univ (fun j => (z.1 j).re)
        (1 + 1 / ((p : ℝ) + 1)) (fun j _ => (abs_lt.mp (hz.1 j).1).2.le)
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, mul_one,
        mul_one_div] at hsum
      have hδ : (p : ℝ) / (p + 1 : ℝ) ≤ 1 := (div_le_iff₀ hp').mpr (by linarith)
      simp only [depth_none, radial, shift, Prod.fst_add, Pi.add_apply, Complex.add_re,
        Complex.ofReal_re, Finset.sum_add_distrib]
      linarith
  · simpa [shift] using hz.2.trans (by norm_num : (1 : ℝ) / 2 < 1)

/-- Bounds for Li's scales, uniform in the base logarithm, the chart
length, the centre `r` and the function `u`. For a potential on a chart,
`Chart.lift_angular` supplies the angular hypothesis. -/
theorem box_skoda (p q : ℕ) {P H : ℝ} (hP : 0 ≤ P) (hH : 0 ≤ H) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧
      ∀ T L : ℝ, 1 ≤ L → ∀ u : LogSpace p q → EReal,
        TubePsh T L P u →
        (∀ r, Inside T r → SlicePoint u r (-H)) →
        (∀ z, ∃ w, radial w = radial z ∧ w.2 = z.2 ∧ (∀ j, |(w.1 j).im| ≤ Real.pi) ∧
          u w = u z) →
        ∀ r, (∀ i, (p : ℝ) + 2 ≤ depth T r i) →
          (∫⁻ z in logBox p q, (u (shift q r + z)).abs) ≤ ENNReal.ofReal A ∧
          (∫⁻ z in logBox p q, Skoda.exponentialWeight α (u (shift q r + z))) ≤
            ENNReal.ofReal A := by
  let := logSpace_haar p q
  obtain ⟨α, A, hα, hA, hloc⟩ := local_skoda volume (isOpen_enlargedBox p q)
    (convex_enlargedBox p q).isPreconnected (isCompact_logBox p q)
    (logBox_subset_enlargedBox p q) hP hH
  refine ⟨α, A, hα, hA, ?_⟩
  rintro T L hL u ⟨hn, φ, hφ, hv⟩ hslice hang r hr
  have hsub (z : LogSpace p q) (hz : z ∈ enlargedBox p q) :=
    shift_enlargedBox_mem_tube hr hz
  refine hloc (fun z => u (shift q r + z)) (fun z => φ (shift q r + z) / L) ?_ ?_ ?_
  · exact (hv.comp_affine (ContinuousLinearMap.id ℂ _) (shift q r)).mono (fun z hz => hsub z hz)
  · intro z hz
    refine ⟨hn _ (hsub z hz), ?_⟩
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hL)]
    exact (div_le_self (abs_nonneg _) hL).trans (hφ _ (hsub z hz))
  · have hi : Inside T r := fun i =>
      le_trans (by linarith [Nat.cast_nonneg (α := ℝ) p]) (hr i)
    obtain ⟨z, hz, hzt, hzu⟩ := hslice r hi
    obtain ⟨w, hw, hwt, hwθ, hwu⟩ := hang z
    refine ⟨w - shift q r, ⟨fun j => ?_, ?_⟩, ?_⟩
    · have hre : (w.1 j).re = r j := congrFun (hw.trans hz) j
      simpa [shift, hre] using hwθ j
    · simpa [shift, hwt] using hzt
    · rwa [add_sub_cancel, hwu]

end UniformSkoda
