module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

/-!
# Polynomial growth along complex lines

For the algebraic connectedness assumption in Li §1 we compare the two
topologies on an affine variety. The functions used in the comparison
are defined off a discriminant. On a line meeting this open set they
have finitely many removable singularities and polynomial growth.
-/

public section
noncomputable section

open Set Filter Polynomial
open scoped Topology

namespace UniformSkoda.Connected

/-- Growth of order at most n on the whole plane. -/
@[expose] def Growth (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C * max 1 ‖z‖ ^ n

theorem Growth.mono {f : ℂ → ℂ} {m n : ℕ} (h : Growth m f) (hm : m ≤ n) : Growth n f := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun z => (h z).trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_max_left _ _) hm) hC⟩

theorem Growth.add {f g : ℂ → ℂ} {n : ℕ} (h : Growth n f) (hg : Growth n g) :
    Growth n (fun z => f z + g z) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun z => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans <| add_le_add (h z) (hg z)

theorem Growth.mul {f g : ℂ → ℂ} {m n : ℕ} (h : Growth m f) (hg : Growth n g) :
    Growth (m + n) (fun z => f z * g z) := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C * D, mul_nonneg hC hD, fun z => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm C D]
  exact mul_le_mul (h z) (hg z) (norm_nonneg _) ((norm_nonneg _).trans (h z))

theorem growth_const (a : ℂ) : Growth 0 (fun _ => a) :=
  ⟨‖a‖, norm_nonneg _, by simp⟩

theorem growth_affine (a b : ℂ) : Growth 1 (fun z => a + z * b) :=
  ((growth_const a).mono (Nat.zero_le 1)).add <|
    (show Growth 1 id from ⟨1, zero_le_one, by simp⟩).mul (growth_const b)

theorem cofinite_nonzero {p : ℂ[X]} (hp : p ≠ 0) : ∀ᶠ z in cofinite, p.eval z ≠ 0 := by
  rw [eventually_cofinite]
  simpa only [ne_eq, not_not, IsRoot.def] using p.finite_setOfPred_isRoot hp

/-- Riemann extension at the finitely many omitted points, followed by
the polynomial growth version of Liouville's theorem. -/
theorem Growth.polynomial {n : ℕ} {f : ℂ → ℂ} {q : ℂ[X]} (h : Growth n f)
    (hq : q ≠ 0) (hd : ∀ z, q.eval z ≠ 0 → DifferentiableAt ℂ f z) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, q.eval z ≠ 0 → p.eval z = f z := by
  classical
  obtain ⟨C, hC, hb⟩ := h
  let F (z : ℂ) := if q.eval z = 0 then limUnder (𝓝[≠] z) f else f z
  have hF (z : ℂ) (hz : q.eval z ≠ 0) : F z = f z := ite_eq_right hz
  have he : Differentiable ℂ F := by
    intro z
    by_cases hz : q.eval z = 0
    · let s := {w : ℂ | (w ≠ z → q.eval w ≠ 0) ∧ ‖w‖ < ‖z‖ + 1}
      have hs : s ∈ 𝓝 z := by
        have hn := (cofinite_nonzero hq).filter_mono (nhdsNE_le_cofinite z)
        exact (eventually_nhdsWithin_iff.mp hn).and
          (continuous_norm.continuousAt.eventually (gt_mem_nhds <| lt_add_one _))
      have h₁ : DifferentiableOn ℂ f (s \ {z}) :=
        fun w hw => (hd w (hw.1.1 hw.2)).differentiableWithinAt
      have h₂ : BddAbove (norm ∘ f '' (s \ {z})) := by
        refine ⟨C * (max 1 (‖z‖ + 1)) ^ n, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        exact (hb w).trans <| mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl hw.1.2.le) _) hC
      apply ((Complex.differentiableOn_update_limUnder_of_bddAbove hs h₁ h₂).differentiableAt
        hs).congr_of_eventuallyEq
      filter_upwards [hs] with w hw
      by_cases hwz : w = z
      · subst w
        simp [F, hz]
      · rw [Function.update_of_ne hwz, hF w (hw.1 hwz)]
    · apply (hd z hz).congr_of_eventuallyEq
      have hn := (cofinite_nonzero hq).filter_mono (nhdsNE_le_cofinite z)
      filter_upwards [eventually_nhdsWithin_iff.mp hn] with w hw
      exact hF w (by by_cases he : w = z; exact he.symm ▸ hz; exact hw he)
  have h₀ : ∀ᶠ z in Bornology.cobounded ℂ, q.eval z ≠ 0 := by
    rw [Metric.cobounded_eq_cocompact]
    exact (cofinite_nonzero hq).filter_mono cocompact_le_cofinite
  obtain ⟨p, hp, hpf⟩ := he.exists_eq_polynomial_eval_of_isBigO_pow (n := n) <|
    Asymptotics.IsBigO.of_bound C <| by
      filter_upwards [h₀, tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
        with z hz h1
      rw [hF z hz, norm_pow]
      simpa only [max_eq_right h1] using hb z
  exact ⟨p, hp, fun z hz => (congrFun hpf z).symm.trans (hF z hz)⟩

variable {ι : Type*}

/-- Restriction of a multivariate polynomial to an affine line. -/
@[expose] def linePoly (x v : ι → ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] ℂ[X] :=
  MvPolynomial.aeval fun i => C (x i) + X * C (v i)

theorem eval_linePoly (x v : ι → ℂ) (P : MvPolynomial ι ℂ) (z : ℂ) :
    (linePoly x v P).eval z = MvPolynomial.eval (x + z • v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q hp hq => rw [map_add, map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, eval_mul, hp, map_mul]
    simp [linePoly]
    exact Or.inl (mul_comm ..)

theorem growth_on_lines (P : MvPolynomial ι ℂ) :
    ∃ n, ∀ x v : ι → ℂ, Growth n fun z => MvPolynomial.eval (x + z • v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun _ _ => by simpa using growth_const a⟩
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    exact ⟨max m n, fun x v => by
      simpa only [map_add] using ((hm x v).mono (le_max_left m n)).add
        ((hn x v).mono (le_max_right m n))⟩
  | mul_X p i hp =>
    obtain ⟨m, hm⟩ := hp
    exact ⟨m + 1, fun x v => by
      simpa using (hm x v).mul (growth_affine (x i) (v i))⟩

end UniformSkoda.Connected
