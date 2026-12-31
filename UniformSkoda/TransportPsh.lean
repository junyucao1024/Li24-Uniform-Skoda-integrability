module

public import PshLines.PshAddition
public import UniformSkoda.Skoda.Statement
import Mathlib.Tactic

/-!
# Positive rescaling and normalization of singular potentials

In Li, §3.2, the map `τ ↦ τ^d` multiplies the base logarithm by `d`.
Multiplication by a positive real number and addition of a finite constant
preserve the genuine PSH germ. The disc calculation uses nonnegative
deficits, including at negative-infinite poles. On a compact fibre we
normalize a bounded perturbation by its actual supremum.
-/

public section
noncomputable section
open Set Filter MeasureTheory PshLines
open scoped Topology ENNReal

namespace UniformSkoda

variable {X : Type*} [TopologicalSpace X] {S : Set X} {u : X → EReal}

/-- Positive rescaling preserves upper semicontinuity at poles. -/
theorem upperSemicontinuousOn_pos_mul (hu : UpperSemicontinuousOn u S)
    {d : ℝ} (hd : 0 < d) :
    UpperSemicontinuousOn (fun x => (d : EReal) * u x) S := by
  have hc : Continuous (fun a : EReal => (d : EReal) * a) := by
    rw [continuous_iff_continuousAt]
    intro a
    exact EReal.Tendsto.const_mul tendsto_id
      (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  exact hc.comp_upperSemicontinuousOn hu fun _ _ h =>
    mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hd.le)

theorem upperSemicontinuousOn_add_coe (hu : UpperSemicontinuousOn u S)
    {ψ : X → ℝ} (hψ : ContinuousOn ψ S) :
    UpperSemicontinuousOn (fun x => u x + (ψ x : EReal)) S := by
  have h : ContinuousOn (fun x => (ψ x : EReal)) S :=
    continuous_coe_real_ereal.comp_continuousOn hψ
  exact fun x hx => UpperSemicontinuousWithinAt.add' (hu x hx) (h.upperSemicontinuousOn x hx)
    (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))

/-- Positive rescaling of the circle deficit in the extended reals. -/
theorem scaled_deficit {d : ℝ} (hd : 0 < d) (C : ℝ) (a : EReal) :
    ((C : EReal) - (d : EReal) * a).toENNReal =
      ENNReal.ofReal d * (((C / d : ℝ) : EReal) - a).toENNReal := by
  have h := EReal.coe_nonneg.mpr hd.le
  rw [← EReal.real_coe_toENNReal, ← EReal.toENNReal_mul h,
    EReal.mul_sub_of_nonneg_of_ne_top h (EReal.coe_ne_top _), ← EReal.coe_mul,
    mul_div_cancel₀ _ hd.ne']

/-- Divide an upper bound for the scaled potential, allowing poles. -/
theorem scaled_upper {d C : ℝ} (hd : 0 < d) {a : EReal}
    (h : (d : EReal) * a ≤ (C : EReal)) : a ≤ ((C / d : ℝ) : EReal) := by
  cases a with
  | bot => exact bot_le
  | top => rw [EReal.coe_mul_top_of_pos hd] at h; exact (not_le.mpr (EReal.coe_lt_top C) h).elim
  | coe x =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, mul_comm] at h
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hd).mpr h)

section PSH

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {v : E → EReal} {U : Set E}

private theorem discPshOn_pos_mul (hv : DiscPshOn v U) {d : ℝ} (hd : 0 < d) :
    DiscPshOn (fun z => (d : EReal) * v z) U := by
  refine ⟨?_, upperSemicontinuousOn_pos_mul hv.upperSemicontinuousOn hd, ?_⟩
  · intro x hx
    have hn := hv.ne_top x hx
    cases he : v x with
    | bot => simp [EReal.coe_mul_bot_of_pos hd]
    | top => exact (hn he).elim
    | coe y => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  · intro x w r hr hdisc C hC
    have h := hv.submean x w r hr hdisc (C/d) (fun z hz => scaled_upper hd (hC z hz))
    simp only [circleDeficit, scaled_deficit hd]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm (ENNReal.ofReal _)]
    exact mul_le_mul_right h _

/-- Stability under the positive scaling in a finite base change. -/
theorem plurisubharmonicOn_pos_mul (hv : PlurisubharmonicOn v U) {d : ℝ} (hd : 0 < d) :
    PlurisubharmonicOn (fun z => (d : EReal) * v z) U := by
  intro x hx
  obtain ⟨V, hV, hxV, hvV⟩ := hv x hx
  exact ⟨V, hV, hxV, discPshOn_pos_mul hvV hd⟩

/-- Addition of a finite constant is valid even at poles. -/
theorem plurisubharmonicOn_add_const (hv : PlurisubharmonicOn v U) (c : ℝ) :
    PlurisubharmonicOn (fun z => v z + (c : EReal)) U :=
  hv.add (fun z _ => plurisubharmonicAt_const _ (EReal.coe_ne_top c) z)

end PSH

/-- A positive multiple of a normalized potential, perturbed by at most
`K`, admits a finite normalization constant of absolute value at most `K`. -/
theorem exists_normalizing_constant (hS : IsCompact S)
    (hu : UpperSemicontinuousOn u S) (hsup : sSup (u '' S) = 0)
    {d : ℝ} (hd : 0 < d) {ψ : X → ℝ} (hψ : ContinuousOn ψ S) {K : ℝ}
    (hK : ∀ x ∈ S, |ψ x| ≤ K) :
    ∃ C : ℝ, |C| ≤ K ∧
      sSup ((fun x => (d : EReal) * u x + ((ψ x - C : ℝ) : EReal)) '' S) = 0 := by
  have hne : S.Nonempty := by
    by_contra! he
    simp [he] at hsup
  obtain ⟨x, hx, hm⟩ := hu.exists_isMaxOn hne hS
  have hx0 : u x = 0 := by
    rw [← hsup]
    exact le_antisymm (le_sSup (mem_image_of_mem u hx))
      (sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact hm hy))
  let v := fun y => (d : EReal) * u y + (ψ y : EReal)
  have hv : UpperSemicontinuousOn v S :=
    upperSemicontinuousOn_add_coe (upperSemicontinuousOn_pos_mul hu hd) hψ
  obtain ⟨y, hy, hmy⟩ := hv.exists_isMaxOn hne hS
  have hlo : ((-K : ℝ) : EReal) ≤ v y := by
    refine le_trans ?_ (hmy hx)
    simpa [v, hx0] using EReal.coe_le_coe_iff.mpr (abs_le.mp (hK x hx)).1
  have hhi : v y ≤ (K : EReal) := by
    have h0 : u y ≤ 0 := (hm hy).trans_eq hx0
    have h := mul_le_mul_of_nonneg_left h0 (EReal.coe_nonneg.mpr hd.le)
    simpa only [mul_zero, zero_add] using
      add_le_add h (EReal.coe_le_coe_iff.mpr (abs_le.mp (hK y hy)).2)
  have he : ((v y).toReal : EReal) = v y :=
    EReal.coe_toReal (hhi.trans_lt (EReal.coe_lt_top K)).ne
      ((EReal.bot_lt_coe _).trans_le hlo).ne'
  rw [← he] at hlo hhi
  refine ⟨(v y).toReal, abs_le.mpr ⟨EReal.coe_le_coe_iff.mp hlo, EReal.coe_le_coe_iff.mp hhi⟩,
    le_antisymm (sSup_le ?_) ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [EReal.coe_sub, sub_eq_add_neg, ← add_assoc]
    change v z - ((v y).toReal : EReal) ≤ 0
    rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
      zero_add, he]
    exact hmy hz
  · apply le_sSup
    refine ⟨y, hy, ?_⟩
    dsimp only
    rw [EReal.coe_sub, sub_eq_add_neg, ← add_assoc]
    change v y - ((v y).toReal : EReal) = 0
    conv_lhs => lhs; rw [← he]
    rw [← EReal.coe_sub, sub_self, EReal.coe_zero]

/-- Exact exponent rescaling and the cost of the two finite shifts.
At a pole both weights remain infinite. -/
theorem exponentialWeight_le_scaled {d α K r C : ℝ} (hd : 0 < d) (hα : 0 < α)
    (hr : |r| ≤ K) (hC : |C| ≤ K) (x : EReal) :
    Skoda.exponentialWeight (d * α) x ≤ ENNReal.ofReal (Real.exp (2 * α * K)) *
      Skoda.exponentialWeight α ((d : EReal) * x + ((r - C : ℝ) : EReal)) := by
  cases x with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hd, EReal.bot_add, Skoda.exponentialWeight_bot hα,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
    exact le_top
  | top =>
    rw [Skoda.exponentialWeight, EReal.coe_mul_top_of_neg (neg_neg_of_pos (mul_pos hd hα)),
      EReal.exp_bot]
    exact bot_le
  | coe x =>
    rw [← EReal.coe_mul, ← EReal.coe_add, Skoda.exponentialWeight_coe,
      Skoda.exponentialWeight_coe, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]
    nlinarith [(abs_le.mp hr).2, (abs_le.mp hC).1]

end UniformSkoda
