module

public import UniformSkoda.Connected.Interpolation
public import UniformSkoda.Connected.Projection
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Tactic

/-!
# Growth of factors of a monic polynomial in a family

To descend a separation of complex points, form the product of the
linear factors in either part of the separation. A single degree bound
works on all lines, independently of how the roots are selected.
-/

public section
noncomputable section

open Set Polynomial
open scoped NNReal

namespace UniformSkoda.Connected

variable {ι : Type} {P : Polynomial (MvPolynomial ι ℂ)}

/-- Distinct roots over one point of the affine base. -/
@[expose] def rootsAt (P : Polynomial (MvPolynomial ι ℂ)) (x : ι → ℂ) : Finset ℂ :=
  (specialize P x).roots.toFinset

theorem mem_rootsAt (h : P.Monic) {x : ι → ℂ} {r : ℂ} :
    r ∈ rootsAt P x ↔ (specialize P x).IsRoot r := by
  rw [rootsAt, Multiset.mem_toFinset, mem_roots (monic_specialize h x).ne_zero]

theorem card_rootsAt_le (h : P.Monic) (x : ι → ℂ) : (rootsAt P x).card ≤ P.natDegree :=
  Multiset.toFinset_card_le _ |>.trans <| (specialize P x).card_roots'.trans_eq (h.natDegree_map _)

open Classical in
/-- The factor of the specialized polynomial corresponding to the
selected roots. This is used at points where all the roots are simple. -/
@[expose] def part (P : Polynomial (MvPolynomial ι ℂ)) (S : Set ((ι → ℂ) × ℂ))
    (x : ι → ℂ) (w : ℂ) : ℂ :=
  ∏ r ∈ rootsAt P x, if (x, r) ∈ S then w - r else 1

private theorem coeff_growth (P : Polynomial (MvPolynomial ι ℂ)) :
    ∃ n, ∀ x v : ι → ℂ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ∀ i ∈ Finset.range P.natDegree,
      ‖(specialize P (x + z • v)).coeff i‖ ≤ C * max 1 ‖z‖ ^ n := by
  choose m hm using fun i => growth_on_lines (P.coeff i)
  let s := Finset.range P.natDegree
  let n := s.sup m
  refine ⟨n, fun x v => ?_⟩
  choose C hC hb using fun i => hm i x v
  refine ⟨∑ j ∈ s, C j, Finset.sum_nonneg fun j _ => hC j, fun z i hi => ?_⟩
  rw [coeff_specialize]
  exact (hb i z).trans (mul_le_mul (Finset.single_le_sum (f := C) (fun j _ => hC j) hi)
    (pow_le_pow_right₀ (le_max_left _ _) (Finset.le_sup (f := m) hi))
    (by positivity) (Finset.sum_nonneg fun j _ => hC j))

private theorem root_bound {p : ℂ[X]} (hp : p.Monic) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ ≤ M)
    {r : ℂ} (hr : p.IsRoot r) : ‖r‖ ≤ M + 1 := by
  let B : ℝ≥0 := ⟨M, hM⟩
  have he : p.cauchyBound ≤ B + 1 := by
    rw [cauchyBound, hp.leadingCoeff, nnNorm_one, div_one]
    apply add_le_add <;> try exact le_rfl
    apply Finset.sup_le
    intro i hi
    exact NNReal.coe_le_coe.mp (hc i hi)
  exact NNReal.coe_le_coe.mpr ((hr.norm_lt_cauchyBound hp.ne_zero).le.trans he)

private theorem norm_part {x : ι → ℂ} {w : ℂ} (h : P.Monic)
    (S : Set ((ι → ℂ) × ℂ)) {M : ℝ} (hM : 1 ≤ M)
    (hr : ∀ r, (specialize P x).IsRoot r → ‖w - r‖ ≤ M) :
    ‖part P S x w‖ ≤ M ^ P.natDegree := by
  classical
  let B : ℝ≥0 := ⟨M, zero_le_one.trans hM⟩
  have hb : 1 ≤ B := NNReal.coe_le_coe.mp hM
  have he : ‖part P S x w‖₊ ≤ B ^ P.natDegree := by
    rw [part, nnNorm_prod]
    refine (Finset.prod_le_pow_card _ _ B ?_).trans
      (pow_le_pow_right₀ hb (card_rootsAt_le h x))
    intro r hr'
    split
    · exact NNReal.coe_le_coe.mp (hr r ((mem_rootsAt h).mp hr'))
    · exact nnNorm_one.le.trans hb
  exact_mod_cast NNReal.coe_le_coe.mpr he

/-- The estimate includes the variable in which the polynomial is evaluated. -/
theorem growth_part (h : P.Monic) (S : Set ((ι → ℂ) × ℂ)) :
    ∃ n, ∀ (x v : ι → ℂ) (a b : ℂ),
      Growth n fun z => part P S (x + z • v) (a + z * b) := by
  obtain ⟨m, hm⟩ := coeff_growth P
  let n := max m 1
  refine ⟨n * P.natDegree, fun x v a b => ?_⟩
  obtain ⟨C, hC, hc⟩ := hm x v
  obtain ⟨A, hA, ha⟩ := (growth_affine a b).mono (le_max_right m 1)
  refine ⟨(A + C + 1) ^ P.natDegree, by positivity, fun z => ?_⟩
  let R := max 1 ‖z‖ ^ n
  have hR : 1 ≤ R := one_le_pow₀ (le_max_left _ _)
  have hR' : 0 ≤ R := zero_le_one.trans hR
  rw [pow_mul, ← mul_pow]
  apply norm_part h S
  · exact one_le_mul_of_one_le_of_one_le (by linarith) hR
  intro r hr
  have hr' : ‖r‖ ≤ C * R + 1 := by
    apply root_bound (monic_specialize h _) (mul_nonneg hC hR') _ hr
    intro i hi
    rw [specialize, h.natDegree_map] at hi
    exact (hc z i hi).trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_max_left _ _) (le_max_left m 1)) hC
  have ha' : ‖a + z * b‖ ≤ A * R := ha z
  exact (norm_sub_le _ _).trans (show _ ≤ (A + C + 1) * R by linarith)

end UniformSkoda.Connected
