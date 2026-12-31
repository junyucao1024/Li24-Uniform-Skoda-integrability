-- Adapted to Lean and Mathlib 4.37.1. See vendor-licenses/calabiyau/SOURCE.txt.
-- Extracted from https://github.com/qinz1yang/differential-geometry.git @ 7a48598d35109aa99d1cc678e2724c213cdf4ff3: DifferentialGeometry/Analysis/Parabolic/Euclidean/HeatPotential/Schauder.lean
-- Locally modified.
module
public import CalabiYau.Analysis.Parabolic.Euclidean.HeatPotential.Schauder.Space

@[expose] public section

-- and its private helpers occur in public declarations.

noncomputable section

open MeasureTheory Real Set Filter
open scoped NNReal RealInnerProductSpace BigOperators

namespace HeatEquation

open CalabiYau.Schauder

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

section Convolution

variable {F : Type*}
  [NormedAddCommGroup F] [NormedSpace Real F]

variable [CompleteSpace F]

theorem heatD2Convolution_time_add_sub_eq_cancel_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t d : Real} (ht : 0 < t) (hd : 0 ≤ d)
    {f : V → F} (hf : HolderWith K alpha f) (v w x : V) :
    heatD2Convolution (t + d) v w f x - heatD2Convolution t v w f x =
      ∫ y : V, (heatD2 (t + d) v w y - heatD2 t v w y) •
        (f (x - y) - f x) := by
  have htplus : 0 < t + d := ht.trans_le (le_add_of_nonneg_right hd)
  have hrawplus := heatD2Convolution_int_of_holder halpha0 halpha1 htplus hf v w x
  have hrawnow := heatD2Convolution_int_of_holder halpha0 halpha1 ht hf v w x
  have hker := (heatD2_int htplus v w).sub (heatD2_int ht v w)
  have hconst := hker.smul_const (f x)
  have hrawdiff := hrawplus.sub hrawnow
  have hcancel : Integrable (fun y : V ↦
      (heatD2 (t + d) v w y - heatD2 t v w y) •
        (f (x - y) - f x)) := by
    refine (hrawdiff.sub hconst).congr (Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.sub_apply, sub_smul, smul_sub]
  unfold heatD2Convolution
  rw [← integral_sub hrawplus hrawnow]
  calc
    (∫ y : V, heatD2 (t + d) v w y • f (x - y) -
        heatD2 t v w y • f (x - y)) =
        ∫ y : V, (heatD2 (t + d) v w y - heatD2 t v w y) •
          (f (x - y) - f x) +
            (heatD2 (t + d) v w y - heatD2 t v w y) • f x := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [sub_smul, smul_sub]
      module
    _ = (∫ y : V, (heatD2 (t + d) v w y - heatD2 t v w y) •
          (f (x - y) - f x)) +
        ∫ y : V, (heatD2 (t + d) v w y - heatD2 t v w y) • f x :=
      integral_add hcancel hconst
    _ = ∫ y : V, (heatD2 (t + d) v w y - heatD2 t v w y) •
        (f (x - y) - f x) := by
      rw [integral_smul_const, integral_sub (heatD2_int htplus v w)
        (heatD2_int ht v w), integral_heatD2_zero htplus,
        integral_heatD2_zero ht, sub_zero, zero_smul, add_zero]

theorem heatD2Convolution_time_add_sub_norm_le_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {t d : Real} (ht : 0 < t) (hd : 0 ≤ d)
    {f : V → F} (hf : HolderWith K alpha f) (v w x : V) :
    ‖heatD2Convolution (t + d) v w f x - heatD2Convolution t v w f x‖ ≤
      d * ‖v‖ * ‖w‖ * (K : Real) * holderSecondTimeHeatScale alpha t *
        heatC2DtHolder (V := V) alpha := by
  rw [heatD2Convolution_time_add_sub_eq_cancel_of_holder
    halpha0 halpha1 ht hd hf]
  have hmajor :=
    (heatD2_time_add_diff_holder_int halpha1 ht hd v w).const_mul (K : Real)
  calc
    ‖∫ y : V, (heatD2 (t + d) v w y - heatD2 t v w y) •
        (f (x - y) - f x)‖ ≤
      ∫ y : V, (K : Real) *
        (‖heatD2 (t + d) v w y - heatD2 t v w y‖ *
          ‖y‖ ^ (alpha : Real)) := by
      apply norm_integral_le_of_norm_le hmajor
      filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      have hshift := holder_shift_bound_heatPotential hf x y
      rw [← Real.norm_eq_abs]
      calc
        ‖heatD2 (t + d) v w y - heatD2 t v w y‖ *
            ‖f (x - y) - f x‖ ≤
          ‖heatD2 (t + d) v w y - heatD2 t v w y‖ *
            ((K : Real) * ‖y‖ ^ (alpha : Real)) := by gcongr
        _ = (K : Real) *
            (‖heatD2 (t + d) v w y - heatD2 t v w y‖ *
              ‖y‖ ^ (alpha : Real)) := by ring
    _ ≤ (K : Real) *
        (d * ‖v‖ * ‖w‖ * holderSecondTimeHeatScale alpha t *
          heatC2DtHolder (V := V) alpha) := by
      rw [integral_const_mul]
      gcongr
      exact heatD2_time_add_diff_holder halpha1 ht hd v w
    _ = d * ‖v‖ * ‖w‖ * (K : Real) * holderSecondTimeHeatScale alpha t *
        heatC2DtHolder (V := V) alpha := by ring

def d2DuhamelTimeHolderConst (alpha : NNReal) (v w : V) (K : NNReal) : Real :=
  ‖v‖ * ‖w‖ * (K : Real) *
    ((6 / (alpha : Real)) * heatC2Holder (V := V) alpha +
      (2 / (2 - (alpha : Real))) * heatC2DtHolder (V := V) alpha)

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
theorem d2DuhamelTimeHolderConst_nonneg {alpha : NNReal} (halpha : alpha ≤ 1)
    (v w : V) (K : NNReal) :
    0 ≤ d2DuhamelTimeHolderConst alpha v w K := by
  have halpha_real : (alpha : Real) ≤ 1 := by exact_mod_cast halpha
  have hfirst : 0 ≤ (6 / (alpha : Real)) * heatC2Holder (V := V) alpha :=
    mul_nonneg (div_nonneg (by norm_num) alpha.coe_nonneg)
      (heatC2Holder_nonneg (V := V) alpha)
  have hsecond : 0 ≤ (2 / (2 - (alpha : Real))) *
      heatC2DtHolder (V := V) alpha :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith))
      (heatC2DtHolder_nonneg (V := V) alpha)
  unfold d2DuhamelTimeHolderConst
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w)) K.coe_nonneg)
    (add_nonneg hfirst hsecond)

theorem heatD2Duhamel_time_add_sub_eq {alpha K : NNReal}
    (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {tau d : Real} (htau : 0 < tau) (hd : 0 ≤ d)
    (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) (tau + d), HolderWith K alpha (f s))
    (v w x : V)
    (hmeasplus : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) (tau + d))))
    (hmeasnow : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) tau))) :
    heatD2Duhamel (tau + d) v w f x - heatD2Duhamel tau v w f x =
      (∫ s : Real in 0..tau,
        heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x) +
      ∫ s : Real in tau..tau + d,
        heatD2Convolution (tau + d - s) v w (f s) x := by
  have htplus : 0 < tau + d := htau.trans_le (le_add_of_nonneg_right hd)
  have hplus := heatD2Duhamel_int_of_holder halpha0 halpha1 htplus f hf v w x hmeasplus
  have hfnow : ∀ s ∈ Icc (0 : Real) tau, HolderWith K alpha (f s) := by
    intro s hs
    exact hf s ⟨hs.1, hs.2.trans (le_add_of_nonneg_right hd)⟩
  have hnow := heatD2Duhamel_int_of_holder halpha0 halpha1 htau f hfnow v w x hmeasnow
  have hplusOld : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      volume 0 tau := by
    apply hplus.mono_set
    rw [uIcc_of_le htau.le, uIcc_of_le htplus.le]
    exact Icc_subset_Icc le_rfl (le_add_of_nonneg_right hd)
  have hplusNew : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      volume tau (tau + d) := by
    apply hplus.mono_set
    rw [uIcc_of_le (le_add_of_nonneg_right hd), uIcc_of_le htplus.le]
    exact Icc_subset_Icc htau.le le_rfl
  have hadd := intervalIntegral.integral_add_adjacent_intervals hplusOld hplusNew
  have holdsub := intervalIntegral.integral_sub hplusOld hnow
  unfold heatD2Duhamel
  calc
    (∫ s : Real in 0..tau + d, heatD2Convolution (tau + d - s) v w (f s) x) -
        ∫ s : Real in 0..tau, heatD2Convolution (tau - s) v w (f s) x =
      ((∫ s : Real in 0..tau, heatD2Convolution (tau + d - s) v w (f s) x) +
        ∫ s : Real in tau..tau + d,
          heatD2Convolution (tau + d - s) v w (f s) x) -
        ∫ s : Real in 0..tau, heatD2Convolution (tau - s) v w (f s) x := by
      rw [hadd]
    _ = (∫ s : Real in 0..tau,
        heatD2Convolution (tau + d - s) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x) +
        ∫ s : Real in tau..tau + d,
          heatD2Convolution (tau + d - s) v w (f s) x := by
      rw [holdsub]
      abel
    _ = (∫ s : Real in 0..tau,
        heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x) +
        ∫ s : Real in tau..tau + d,
          heatD2Convolution (tau + d - s) v w (f s) x := by
      congr 2
      funext s
      congr 3
      ring

private theorem heatD2Duhamel_time_add_sub_norm_le_large
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {tau d : Real} (htau : 0 < tau) (htd : tau ≤ d)
    (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) (tau + d), HolderWith K alpha (f s))
    (v w x : V)
    (hmeasplus : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) (tau + d))))
    (hmeasnow : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) tau))) :
    ‖heatD2Duhamel (tau + d) v w f x - heatD2Duhamel tau v w f x‖ ≤
      d2DuhamelTimeHolderConst alpha v w K * d ^ ((alpha : Real) / 2) := by
  have hd : 0 < d := htau.trans_le htd
  have htplus : 0 < tau + d := htau.trans (lt_add_of_pos_right tau hd)
  have hfnow : ∀ s ∈ Icc (0 : Real) tau, HolderWith K alpha (f s) := by
    intro s hs
    exact hf s ⟨hs.1, hs.2.trans (le_add_of_nonneg_right hd.le)⟩
  have hplus := heatD2Duhamel_norm_of_holder
    halpha0 halpha1 htplus f hf v w x hmeasplus
  have hnow := heatD2Duhamel_norm_of_holder
    halpha0 halpha1 htau f hfnow v w x hmeasnow
  let p : Real := (alpha : Real) / 2
  have hp0 : 0 ≤ p := by
    dsimp [p]
    positivity
  have hp1 : p ≤ 1 := by
    have halpha_real : (alpha : Real) ≤ 1 := by exact_mod_cast halpha1
    dsimp [p]
    linarith
  have htauPow : tau ^ p ≤ d ^ p :=
    Real.rpow_le_rpow htau.le htd hp0
  have htplusPow : (tau + d) ^ p ≤ 2 * d ^ p := by
    calc
      (tau + d) ^ p ≤ (2 * d) ^ p := by
        apply Real.rpow_le_rpow htplus.le
        · linarith
        · exact hp0
      _ = 2 ^ p * d ^ p := Real.mul_rpow (by norm_num) hd.le
      _ ≤ 2 * d ^ p := by
        gcongr
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : Real) ≤ 2) hp1
  have hduh : 0 ≤ d2DuhamelHolderConst alpha v w K := by
    unfold d2DuhamelHolderConst
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w)) K.coe_nonneg)
      (heatC2Holder_nonneg (V := V) alpha)
  calc
    ‖heatD2Duhamel (tau + d) v w f x - heatD2Duhamel tau v w f x‖ ≤
        ‖heatD2Duhamel (tau + d) v w f x‖ + ‖heatD2Duhamel tau v w f x‖ :=
      norm_sub_le _ _
    _ ≤ d2DuhamelHolderConst alpha v w K *
          ((2 / (alpha : Real)) * (tau + d) ^ p) +
        d2DuhamelHolderConst alpha v w K *
          ((2 / (alpha : Real)) * tau ^ p) := add_le_add hplus hnow
    _ ≤ d2DuhamelHolderConst alpha v w K *
          ((2 / (alpha : Real)) * (2 * d ^ p)) +
        d2DuhamelHolderConst alpha v w K *
          ((2 / (alpha : Real)) * d ^ p) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htplusPow (by positivity)) hduh)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htauPow (by positivity)) hduh)
    _ ≤ d2DuhamelTimeHolderConst alpha v w K * d ^ p := by
      unfold d2DuhamelHolderConst d2DuhamelTimeHolderConst
      have hlate : 0 ≤ (2 / (2 - (alpha : Real))) *
          heatC2DtHolder (V := V) alpha := by
        have halpha_real : (alpha : Real) ≤ 1 := by exact_mod_cast halpha1
        exact mul_nonneg (div_nonneg (by norm_num) (by linarith))
          (heatC2DtHolder_nonneg (V := V) alpha)
      have hbase : 0 ≤ ‖v‖ * ‖w‖ * (K : Real) := by positivity
      have hpow : 0 ≤ d ^ p := Real.rpow_nonneg hd.le p
      calc
        (‖v‖ * ‖w‖ * (K : Real) * heatC2Holder alpha) *
              (2 / (alpha : Real) * (2 * d ^ p)) +
            (‖v‖ * ‖w‖ * (K : Real) * heatC2Holder alpha) *
              (2 / (alpha : Real) * d ^ p) =
            (‖v‖ * ‖w‖ * (K : Real)) *
              ((6 / (alpha : Real)) * heatC2Holder alpha) * d ^ p := by ring
        _ ≤ (‖v‖ * ‖w‖ * (K : Real)) *
              ((6 / (alpha : Real)) * heatC2Holder alpha +
                (2 / (2 - (alpha : Real))) * heatC2DtHolder alpha) *
              d ^ p := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlate) hbase) hpow

private theorem heatD2Duhamel_time_add_new_norm_le
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {tau d : Real} (htau : 0 ≤ tau) (hd : 0 < d) (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) (tau + d), HolderWith K alpha (f s))
    (v w x : V)
    (hnew : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      volume tau (tau + d)) :
    ‖∫ s : Real in tau..tau + d,
        heatD2Convolution (tau + d - s) v w (f s) x‖ ≤
      d2DuhamelHolderConst alpha v w K *
        ((2 / (alpha : Real)) * d ^ ((alpha : Real) / 2)) := by
  have hscale : IntervalIntegrable
      (fun s : Real ↦ holderHeatScale alpha (tau + d - s))
      volume tau (tau + d) := by
    have hs :=
      (holderHeatScale_intervalIntegrable halpha0 0 d).comp_sub_left (tau + d)
    simpa only [sub_zero, add_sub_cancel_right] using hs.symm
  calc
    ‖∫ s : Real in tau..tau + d,
        heatD2Convolution (tau + d - s) v w (f s) x‖ ≤
      ∫ s : Real in tau..tau + d,
        ‖heatD2Convolution (tau + d - s) v w (f s) x‖ :=
      intervalIntegral.norm_integral_le_integral_norm
        (le_add_of_nonneg_right hd.le)
    _ ≤ ∫ s : Real in tau..tau + d,
        d2DuhamelHolderConst alpha v w K *
          holderHeatScale alpha (tau + d - s) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo
        (le_add_of_nonneg_right hd.le) hnew.norm
        (hscale.const_mul (d2DuhamelHolderConst alpha v w K))
      intro s hs
      have htime : 0 < tau + d - s := sub_pos.mpr hs.2
      rw [heatD2Convolution_eq_cancel_of_holder halpha0 halpha1 htime
        (hf s ⟨htau.trans hs.1.le, hs.2.le⟩) v w x]
      refine (heatD2Cancel_norm_of_holder halpha1 htime
        (hf s ⟨htau.trans hs.1.le, hs.2.le⟩) v w x).trans_eq ?_
      unfold d2DuhamelHolderConst
      ring
    _ = d2DuhamelHolderConst alpha v w K *
        ((2 / (alpha : Real)) * d ^ ((alpha : Real) / 2)) := by
      rw [intervalIntegral.integral_const_mul,
        holderHeatScale_terminal_interval_int halpha0, add_sub_cancel_left]

private theorem heatD2Duhamel_time_add_late_norm_le
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {tau d : Real} (hd : 0 < d) (hdt : d < tau)
    (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) (tau + d), HolderWith K alpha (f s))
    (v w x : V)
    (hq : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution ((tau - s) + d) v w (f s) x -
        heatD2Convolution (tau - s) v w (f s) x)
      volume 0 (tau - d)) :
    ‖∫ s : Real in 0..tau - d,
        heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x‖ ≤
      (‖v‖ * ‖w‖ * (K : Real) * heatC2DtHolder (V := V) alpha) *
        ((2 / (2 - (alpha : Real))) * d ^ ((alpha : Real) / 2)) := by
  let B : Real := ‖v‖ * ‖w‖ * (K : Real) * heatC2DtHolder (V := V) alpha
  have hB : 0 ≤ B := by
    unfold B
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w)) K.coe_nonneg)
      (heatC2DtHolder_nonneg (V := V) alpha)
  have hscale0 := holderSecondTimeHeatScale_intervalIntegrable
    (alpha := alpha) hd hdt.le
  have hscale : IntervalIntegrable
      (fun s : Real ↦ holderSecondTimeHeatScale alpha (tau - s))
      volume 0 (tau - d) := by
    have hs := hscale0.comp_sub_left tau
    simpa only [sub_self] using hs.symm
  have halpha2 : alpha < 2 := halpha1.trans_lt (by norm_num)
  calc
    ‖∫ s : Real in 0..tau - d,
        heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x‖ ≤
      ∫ s : Real in 0..tau - d,
        ‖heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x‖ :=
      intervalIntegral.norm_integral_le_integral_norm (sub_nonneg.mpr hdt.le)
    _ ≤ ∫ s : Real in 0..tau - d,
        (d * B) * holderSecondTimeHeatScale alpha (tau - s) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo
        (sub_nonneg.mpr hdt.le) hq.norm (hscale.const_mul (d * B))
      intro s hs
      have htime : 0 < tau - s := by linarith [hs.2]
      have hfs : HolderWith K alpha (f s) :=
        hf s ⟨hs.1.le, by linarith [hs.2]⟩
      refine (heatD2Convolution_time_add_sub_norm_le_of_holder
        halpha0 halpha1 htime hd.le hfs v w x).trans_eq ?_
      unfold B
      ring_nf
    _ = B * (d *
        ∫ u : Real in d..tau, holderSecondTimeHeatScale alpha u) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left]
      simp only [sub_sub_cancel]
      ring_nf
    _ ≤ B * ((2 / (2 - (alpha : Real))) *
        d ^ ((alpha : Real) / 2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_holderSecondTimeHeatScale_integral_le halpha2 hd hdt.le) hB
    _ = (‖v‖ * ‖w‖ * (K : Real) * heatC2DtHolder alpha) *
        ((2 / (2 - (alpha : Real))) * d ^ ((alpha : Real) / 2)) := by
      rfl

private theorem heatD2Duhamel_time_add_near_norm_le
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {tau d : Real} (hd : 0 < d) (hdt : d < tau)
    (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) (tau + d), HolderWith K alpha (f s))
    (v w x : V)
    (hq : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution ((tau - s) + d) v w (f s) x -
        heatD2Convolution (tau - s) v w (f s) x)
      volume (tau - d) tau) :
    ‖∫ s : Real in tau - d..tau,
        heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x‖ ≤
      d2DuhamelHolderConst alpha v w K *
        ((4 / (alpha : Real)) * d ^ ((alpha : Real) / 2)) := by
  have hscale : IntervalIntegrable
      (fun s : Real ↦ holderHeatScale alpha (tau - s))
      volume (tau - d) tau := by
    have hs :=
      (holderHeatScale_intervalIntegrable halpha0 0 d).comp_sub_left tau
    simpa only [sub_zero] using hs.symm
  have hC : 0 ≤ d2DuhamelHolderConst alpha v w K := by
    unfold d2DuhamelHolderConst
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w)) K.coe_nonneg)
      (heatC2Holder_nonneg (V := V) alpha)
  calc
    ‖∫ s : Real in tau - d..tau,
        heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x‖ ≤
      ∫ s : Real in tau - d..tau,
        ‖heatD2Convolution ((tau - s) + d) v w (f s) x -
          heatD2Convolution (tau - s) v w (f s) x‖ :=
      intervalIntegral.norm_integral_le_integral_norm (sub_le_self tau hd.le)
    _ ≤ ∫ s : Real in tau - d..tau,
        (2 * d2DuhamelHolderConst alpha v w K) *
          holderHeatScale alpha (tau - s) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo
        (sub_le_self tau hd.le) hq.norm
        (hscale.const_mul (2 * d2DuhamelHolderConst alpha v w K))
      intro s hs
      have htime : 0 < tau - s := sub_pos.mpr hs.2
      have htimeplus : 0 < (tau - s) + d :=
        htime.trans_le (le_add_of_nonneg_right hd.le)
      have hfs : HolderWith K alpha (f s) :=
        hf s ⟨by linarith [hs.1, hdt], by linarith [hs.2]⟩
      have hplus : ‖heatD2Convolution ((tau - s) + d) v w (f s) x‖ ≤
          d2DuhamelHolderConst alpha v w K *
            holderHeatScale alpha ((tau - s) + d) := by
        rw [heatD2Convolution_eq_cancel_of_holder
          halpha0 halpha1 htimeplus hfs v w x]
        refine (heatD2Cancel_norm_of_holder halpha1 htimeplus hfs v w x).trans_eq ?_
        unfold d2DuhamelHolderConst
        ring
      have hnow : ‖heatD2Convolution (tau - s) v w (f s) x‖ ≤
          d2DuhamelHolderConst alpha v w K * holderHeatScale alpha (tau - s) := by
        rw [heatD2Convolution_eq_cancel_of_holder halpha0 halpha1 htime hfs v w x]
        refine (heatD2Cancel_norm_of_holder halpha1 htime hfs v w x).trans_eq ?_
        unfold d2DuhamelHolderConst
        ring
      have hscaleAdd := holderHeatScale_add_le halpha1 htime hd.le
      calc
        ‖heatD2Convolution ((tau - s) + d) v w (f s) x -
            heatD2Convolution (tau - s) v w (f s) x‖ ≤
          ‖heatD2Convolution ((tau - s) + d) v w (f s) x‖ +
            ‖heatD2Convolution (tau - s) v w (f s) x‖ := norm_sub_le _ _
        _ ≤ d2DuhamelHolderConst alpha v w K *
              holderHeatScale alpha ((tau - s) + d) +
            d2DuhamelHolderConst alpha v w K *
              holderHeatScale alpha (tau - s) := add_le_add hplus hnow
        _ ≤ d2DuhamelHolderConst alpha v w K * holderHeatScale alpha (tau - s) +
            d2DuhamelHolderConst alpha v w K * holderHeatScale alpha (tau - s) := by
          gcongr
        _ = (2 * d2DuhamelHolderConst alpha v w K) *
            holderHeatScale alpha (tau - s) := by ring
    _ = d2DuhamelHolderConst alpha v w K *
        ((4 / (alpha : Real)) * d ^ ((alpha : Real) / 2)) := by
      rw [intervalIntegral.integral_const_mul,
        holderHeatScale_terminal_interval_int halpha0, sub_sub_cancel]
      ring

private theorem heatD2Duhamel_time_add_sub_norm_le_small
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {tau d : Real} (htau : 0 < tau) (hd : 0 < d) (hdt : d < tau)
    (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) (tau + d), HolderWith K alpha (f s))
    (v w x : V)
    (hmeasplus : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) (tau + d))))
    (hmeasnow : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) tau))) :
    ‖heatD2Duhamel (tau + d) v w f x - heatD2Duhamel tau v w f x‖ ≤
      d2DuhamelTimeHolderConst alpha v w K * d ^ ((alpha : Real) / 2) := by
  have htplus : 0 < tau + d := htau.trans (lt_add_of_pos_right tau hd)
  have hplus := heatD2Duhamel_int_of_holder
    halpha0 halpha1 htplus f hf v w x hmeasplus
  have hfnow : ∀ s ∈ Icc (0 : Real) tau, HolderWith K alpha (f s) := by
    intro s hs
    exact hf s ⟨hs.1, hs.2.trans (le_add_of_nonneg_right hd.le)⟩
  have hnow := heatD2Duhamel_int_of_holder
    halpha0 halpha1 htau f hfnow v w x hmeasnow
  have hplusOld : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      volume 0 tau := by
    apply hplus.mono_set
    rw [uIcc_of_le htau.le, uIcc_of_le htplus.le]
    exact Icc_subset_Icc le_rfl (le_add_of_nonneg_right hd.le)
  have hnew : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      volume tau (tau + d) := by
    apply hplus.mono_set
    rw [uIcc_of_le (le_add_of_nonneg_right hd.le), uIcc_of_le htplus.le]
    exact Icc_subset_Icc htau.le le_rfl
  have hq : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution ((tau - s) + d) v w (f s) x -
        heatD2Convolution (tau - s) v w (f s) x)
      volume 0 tau := by
    have hraw := hplusOld.sub hnow
    refine hraw.congr ?_
    intro s _
    ring_nf
  have hlate : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution ((tau - s) + d) v w (f s) x -
        heatD2Convolution (tau - s) v w (f s) x)
      volume 0 (tau - d) := by
    apply hq.mono_set
    rw [uIcc_of_le (sub_nonneg.mpr hdt.le), uIcc_of_le htau.le]
    exact Icc_subset_Icc le_rfl (sub_le_self tau hd.le)
  have hnear : IntervalIntegrable
      (fun s : Real ↦ heatD2Convolution ((tau - s) + d) v w (f s) x -
        heatD2Convolution (tau - s) v w (f s) x)
      volume (tau - d) tau := by
    apply hq.mono_set
    rw [uIcc_of_le (sub_le_self tau hd.le), uIcc_of_le htau.le]
    exact Icc_subset_Icc (sub_nonneg.mpr hdt.le) le_rfl
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hlate hnear
  have hlateBound := heatD2Duhamel_time_add_late_norm_le
    halpha0 halpha1 hd hdt f hf v w x hlate
  have hnearBound := heatD2Duhamel_time_add_near_norm_le
    halpha0 halpha1 hd hdt f hf v w x hnear
  have hnewBound := heatD2Duhamel_time_add_new_norm_le
    halpha0 halpha1 htau.le hd f hf v w x hnew
  rw [heatD2Duhamel_time_add_sub_eq halpha0 halpha1 htau hd.le
    f hf v w x hmeasplus hmeasnow, ← hsplit]
  calc
    ‖((∫ s : Real in 0..tau - d,
          heatD2Convolution (tau - s + d) v w (f s) x -
            heatD2Convolution (tau - s) v w (f s) x) +
        ∫ s : Real in tau - d..tau,
          heatD2Convolution (tau - s + d) v w (f s) x -
            heatD2Convolution (tau - s) v w (f s) x) +
      ∫ s : Real in tau..tau + d,
        heatD2Convolution (tau + d - s) v w (f s) x‖ ≤
      ‖∫ s : Real in 0..tau - d,
          heatD2Convolution (tau - s + d) v w (f s) x -
            heatD2Convolution (tau - s) v w (f s) x‖ +
        ‖∫ s : Real in tau - d..tau,
          heatD2Convolution (tau - s + d) v w (f s) x -
            heatD2Convolution (tau - s) v w (f s) x‖ +
        ‖∫ s : Real in tau..tau + d,
          heatD2Convolution (tau + d - s) v w (f s) x‖ := by
      exact (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖v‖ * ‖w‖ * (K : Real) * heatC2DtHolder alpha) *
          ((2 / (2 - (alpha : Real))) * d ^ ((alpha : Real) / 2)) +
        d2DuhamelHolderConst alpha v w K *
          ((4 / (alpha : Real)) * d ^ ((alpha : Real) / 2)) +
        d2DuhamelHolderConst alpha v w K *
          ((2 / (alpha : Real)) * d ^ ((alpha : Real) / 2)) :=
      add_le_add (add_le_add hlateBound hnearBound) hnewBound
    _ = d2DuhamelTimeHolderConst alpha v w K * d ^ ((alpha : Real) / 2) := by
      unfold d2DuhamelHolderConst d2DuhamelTimeHolderConst
      ring

theorem heatD2Duhamel_time_add_sub_norm_le_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {tau d : Real} (htau : 0 < tau) (hd : 0 ≤ d)
    (f : Real → V → F)
    (hf : ∀ s ∈ Icc (0 : Real) (tau + d), HolderWith K alpha (f s))
    (v w x : V)
    (hmeasplus : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau + d - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) (tau + d))))
    (hmeasnow : AEStronglyMeasurable
      (fun s : Real ↦ heatD2Convolution (tau - s) v w (f s) x)
      (volume.restrict (uIoc (0 : Real) tau))) :
    ‖heatD2Duhamel (tau + d) v w f x - heatD2Duhamel tau v w f x‖ ≤
      d2DuhamelTimeHolderConst alpha v w K * d ^ ((alpha : Real) / 2) := by
  by_cases hd0 : d = 0
  · subst d
    simp only [add_zero, sub_self, norm_zero]
    rw [Real.zero_rpow]
    · simp
    · positivity
  have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  by_cases htd : tau ≤ d
  · exact heatD2Duhamel_time_add_sub_norm_le_large
      halpha0 halpha1 htau htd f hf v w x hmeasplus hmeasnow
  · exact heatD2Duhamel_time_add_sub_norm_le_small
      halpha0 halpha1 htau hdpos (lt_of_not_ge htd)
      f hf v w x hmeasplus hmeasnow

theorem heatD2Duhamel_time_norm_sub_le_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha ≤ 1)
    {s t : Real} (hs : 0 < s) (ht : 0 < t)
    (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) (max s t), HolderWith K alpha (f r))
    (v w x : V)
    (hmeass : AEStronglyMeasurable
      (fun r : Real ↦ heatD2Convolution (s - r) v w (f r) x)
      (volume.restrict (uIoc (0 : Real) s)))
    (hmeast : AEStronglyMeasurable
      (fun r : Real ↦ heatD2Convolution (t - r) v w (f r) x)
      (volume.restrict (uIoc (0 : Real) t))) :
    ‖heatD2Duhamel t v w f x - heatD2Duhamel s v w f x‖ ≤
      d2DuhamelTimeHolderConst alpha v w K *
        |t - s| ^ ((alpha : Real) / 2) := by
  rcases le_total s t with hst | hts
  · have heq : s + (t - s) = t := by ring
    have hf' : ∀ r ∈ Icc (0 : Real) (s + (t - s)),
        HolderWith K alpha (f r) := by
      rw [heq]
      simpa only [max_eq_right hst] using hf
    have h := heatD2Duhamel_time_add_sub_norm_le_of_holder
      halpha0 halpha1 hs (sub_nonneg.mpr hst) f hf' v w x (by
        simpa only [heq] using hmeast) hmeass
    simpa only [heq, abs_of_nonneg (sub_nonneg.mpr hst)] using h
  · have heq : t + (s - t) = s := by ring
    have hf' : ∀ r ∈ Icc (0 : Real) (t + (s - t)),
        HolderWith K alpha (f r) := by
      rw [heq]
      simpa only [max_eq_left hts] using hf
    have h := heatD2Duhamel_time_add_sub_norm_le_of_holder
      halpha0 halpha1 ht (sub_nonneg.mpr hts) f hf' v w x (by
        simpa only [heq] using hmeass) hmeast
    simpa only [heq, norm_sub_rev,
      abs_of_nonpos (sub_nonpos.mpr hts), neg_sub] using h

def d2DuhamelParabolicHolderConst (alpha : NNReal) (v w : V) (K : NNReal) : Real :=
  d2DuhamelSpaceHolderConst alpha v w K + d2DuhamelTimeHolderConst alpha v w K

omit [Nontrivial V] [NormedAddCommGroup F] [NormedSpace Real F]
  [CompleteSpace F] in
theorem d2DuhamelParabolicHolderConst_nonneg {alpha : NNReal} (halpha : alpha ≤ 1)
    (v w : V) (K : NNReal) :
    0 ≤ d2DuhamelParabolicHolderConst alpha v w K := by
  exact add_nonneg (d2DuhamelSpaceHolderConst_nonneg (V := V) halpha v w K)
    (d2DuhamelTimeHolderConst_nonneg (V := V) halpha v w K)

theorem heatD2Duhamel_parabolic_norm_sub_le_of_holder
    {alpha K : NNReal} (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    {s t : Real} (hs : 0 < s) (ht : 0 < t)
    (f : Real → V → F)
    (hf : ∀ r ∈ Icc (0 : Real) (max s t), HolderWith K alpha (f r))
    (v w x y : V)
    (hmeastx : AEStronglyMeasurable
      (fun r : Real ↦ heatD2Convolution (t - r) v w (f r) x)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeasty : AEStronglyMeasurable
      (fun r : Real ↦ heatD2Convolution (t - r) v w (f r) y)
      (volume.restrict (uIoc (0 : Real) t)))
    (hmeassy : AEStronglyMeasurable
      (fun r : Real ↦ heatD2Convolution (s - r) v w (f r) y)
      (volume.restrict (uIoc (0 : Real) s))) :
    ‖heatD2Duhamel t v w f x - heatD2Duhamel s v w f y‖ ≤
      d2DuhamelParabolicHolderConst alpha v w K *
        (max (|t - s| ^ (1 / 2 : Real)) ‖x - y‖) ^ (alpha : Real) := by
  have halpha_le : alpha ≤ 1 := halpha1.le
  have hft : ∀ r ∈ Icc (0 : Real) t, HolderWith K alpha (f r) := by
    intro r hr
    exact hf r ⟨hr.1, hr.2.trans (le_max_right s t)⟩
  have hspace := heatD2Duhamel_norm_sub_le_of_holder
    halpha0 halpha1 ht f hft v w x y hmeastx hmeasty
  have htime := heatD2Duhamel_time_norm_sub_le_of_holder
    halpha0 halpha_le hs ht f hf v w y hmeassy hmeasty
  let D : Real := max (|t - s| ^ (1 / 2 : Real)) ‖x - y‖
  have hspaceD : ‖x - y‖ ^ (alpha : Real) ≤ D ^ (alpha : Real) := by
    apply Real.rpow_le_rpow (norm_nonneg _) (le_max_right _ _) alpha.coe_nonneg
  have htimeD : |t - s| ^ ((alpha : Real) / 2) ≤ D ^ (alpha : Real) := by
    have hhalf : |t - s| ^ (1 / 2 : Real) ≤ D := le_max_left _ _
    calc
      |t - s| ^ ((alpha : Real) / 2) =
          (|t - s| ^ (1 / 2 : Real)) ^ (alpha : Real) := by
        rw [← Real.rpow_mul (abs_nonneg _)]
        congr 1
        ring
      _ ≤ D ^ (alpha : Real) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _)
          hhalf alpha.coe_nonneg
  have hCs := d2DuhamelSpaceHolderConst_nonneg (V := V) halpha_le v w K
  have hCt := d2DuhamelTimeHolderConst_nonneg (V := V) halpha_le v w K
  calc
    ‖heatD2Duhamel t v w f x - heatD2Duhamel s v w f y‖ =
        ‖(heatD2Duhamel t v w f x - heatD2Duhamel t v w f y) +
          (heatD2Duhamel t v w f y - heatD2Duhamel s v w f y)‖ := by
      congr 1
      abel
    _ ≤ ‖heatD2Duhamel t v w f x - heatD2Duhamel t v w f y‖ +
          ‖heatD2Duhamel t v w f y - heatD2Duhamel s v w f y‖ := norm_add_le _ _
    _ ≤ d2DuhamelSpaceHolderConst alpha v w K * ‖x - y‖ ^ (alpha : Real) +
        d2DuhamelTimeHolderConst alpha v w K * |t - s| ^ ((alpha : Real) / 2) :=
      add_le_add (by simpa only [norm_sub_rev] using hspace) htime
    _ ≤ d2DuhamelSpaceHolderConst alpha v w K * D ^ (alpha : Real) +
        d2DuhamelTimeHolderConst alpha v w K * D ^ (alpha : Real) :=
      add_le_add (mul_le_mul_of_nonneg_left hspaceD hCs)
        (mul_le_mul_of_nonneg_left htimeD hCt)
    _ = d2DuhamelParabolicHolderConst alpha v w K * D ^ (alpha : Real) := by
      unfold d2DuhamelParabolicHolderConst
      ring


end Convolution

end HeatEquation
