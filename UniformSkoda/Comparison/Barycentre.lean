module

public import UniformSkoda.LogSimplex
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-!
# What a barycentre estimate would give

For comparison with Analysis & PDE, p. 2253. A lower bound at the centre
together with a global upper bound suffices for a convex function. Here
the simplex may have arbitrary size, and even be a single point.
-/

public section
noncomputable section

namespace UniformSkoda.Comparison

open Set

/-- All `p+1` logarithmic depths at this point are equal. -/
@[expose] def centre (p : ℕ) (T : ℝ) : Fin p → ℝ := fun _ => T / (p + 1 : ℝ)

theorem depth_centre (p : ℕ) (T : ℝ) (i : Option (Fin p)) :
    depth T (centre p T) i = T / (p + 1 : ℝ) := by
  cases i with
  | some i => rfl
  | none =>
    simp only [depth_none, centre, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring

variable {p : ℕ} {T : ℝ}

theorem centre_inside (hT : (p : ℝ) + 1 ≤ T) : Inside T (centre p T) := by
  intro i
  rw [depth_centre, le_div_iff₀ (by positivity), one_mul]
  exact hT

theorem depth_le_shift {x : Fin p → ℝ} (hx : Inside T x) (i : Option (Fin p)) :
    depth T x i ≤ T - p := by
  classical
  have h := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hx j)
  rw [Finset.sum_const, Finset.sum_erase_eq_sub (Finset.mem_univ i), sum_depth,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_option,
    Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul] at h
  linarith

/-- Extrapolate from the barycentre with a coefficient depending only on
dimension. No loss proportional to the diameter of the simplex occurs. -/
theorem centre_complement (hT : (p : ℝ) + 1 ≤ T) {x : Fin p → ℝ} (hx : Inside T x) :
    ∃ y : Fin p → ℝ, Inside T y ∧ mix ((p : ℝ) + 2)⁻¹ y x = centre p T := by
  let θ := ((p : ℝ) + 2)⁻¹
  have hθ : θ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) p])
  obtain ⟨y, heq, hy⟩ := exists_complement T (centre p T) x hθ
  refine ⟨y, ?_, heq⟩
  intro j
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hθ)
  rw [hy, depth_centre]
  calc
    _ ≤ T / (p + 1 : ℝ) - θ * (T - p) := by
      dsimp [θ]
      field_simp
      linarith
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left (depth_le_shift hx j)
        (by unfold θ; positivity)) _

/-- The valid convexity step of the published proof of Lemma 2.6. -/
theorem lower_of_centre (hT : (p : ℝ) + 1 ≤ T) {f : (Fin p → ℝ) → ℝ}
    (hf : ConvexOn ℝ {x | Inside T x} f) {a b : ℝ}
    (hupper : ∀ x, Inside T x → f x ≤ b)
    (hcentre : a ≤ f (centre p T)) {x : Fin p → ℝ} (hx : Inside T x) :
    (p + 2 : ℝ) * a - (p + 1 : ℝ) * b ≤ f x := by
  obtain ⟨y, hy, heq⟩ := centre_complement hT hx
  let θ := ((p : ℝ) + 2)⁻¹
  have hθ : θ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) p])
  have h := hf.2 (show y ∈ {x | Inside T x} from hy)
    (show x ∈ {x | Inside T x} from hx) (sub_nonneg.mpr hθ.le)
    (show 0 ≤ θ by unfold θ; positivity) (sub_add_cancel _ _)
  change f (mix θ y x) ≤ (1 - θ) * f y + θ * f x at h
  rw [show mix θ y x = _ from heq] at h
  have h' := hcentre.trans (h.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (hupper y hy) (sub_nonneg.mpr hθ.le)) (θ * f x)))
  dsimp [θ] at h'
  field_simp at h'
  linarith

end UniformSkoda.Comparison
