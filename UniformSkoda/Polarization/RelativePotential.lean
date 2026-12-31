module

public import UniformSkoda.Polarization.RatioBound
public import UniformSkoda.TransportFS
import Mathlib.Tactic

/-!
# The relative potential on the original fibre

Li §3.2, first paragraph. Evaluate both linear systems in a common
frame. The frame itself may vary discontinuously with the point.
Changing to projective charts subtracts the logarithm of a scalar.
The difference of the two corrections is exactly the logarithm of
a nonvanishing regular function times a constant, proving continuity.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter
open scoped Topology
open Stacks.Ample
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open UniformSkoda.Punctured UniformSkoda.Punctured.ComplexFibre

namespace UniformSkoda.Polarization.Sheaf.Embedding

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {L : Z.Modules} [IsInvertibleModule Z L]
    {m n : ℕ} (e : Embedding L (complexBase π) m) (f : Embedding L (complexBase π) n)

    {x : ComplexFibre π q} {i : Fin e.d} {j : Fin f.d}

/-- Add this function divided by the base logarithm to an f-potential
to obtain an e-potential, before normalizing its supremum. -/
@[expose] def relativePotential (x : ComplexFibre π q) : ℝ :=
  fsPotential n (f.vector x) - fsPotential m (e.vector x)

theorem relativePotential_symm (x : ComplexFibre π q) :
    f.relativePotential e x = -e.relativePotential f x := (neg_sub _ _).symm

theorem relativePotential_eq (hm : 0 < m) (hn : 0 < n)
    (hi : toProjective e.map e.projection_eq x ∈ patch i)
    (hj : toProjective f.map f.projection_eq x ∈ patch j) :
    e.relativePotential f x =
      fsPotential n (lift j (toProjective f.map f.projection_eq x)) -
      fsPotential m (lift i (toProjective e.map e.projection_eq x)) +
      (2 / ((m : ℝ) * n)) * Real.log ‖SchemePoint.value (e.relative f i j) x.val‖ := by
  have hei := e.vector_ne_zero hi
  have hfj := f.vector_ne_zero hj
  rw [relativePotential, e.lift_eq hi, f.lift_eq hj,
    fsPotential_smul (inv_ne_zero hei) (e.vector_ne_zero' x),
    fsPotential_smul (inv_ne_zero hfj) (f.vector_ne_zero' x),
    norm_inv, norm_inv, Real.log_inv, Real.log_inv, e.value_relative f hn hi j, norm_div,
    norm_pow, norm_pow, Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.mpr hfj))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hei)), Real.log_pow, Real.log_pow]
  field_simp
  ring

theorem continuousAt_fs_lift (hi : toProjective e.map e.projection_eq x ∈ patch i) :
    ContinuousAt (fun y : ComplexFibre π q =>
      fsPotential m (lift i (toProjective e.map e.projection_eq y))) x := by
  have h : ContinuousOn (fun P => fsPotential m (lift i P)) (patch i) :=
    continuousOn_fsPotential (fun _ hx => (continuousAt_lift hx).continuousWithinAt)
      (fun _ hx => lift_ne_zero hx) _
  exact (h.continuousAt ((open_patch i).mem_nhds hi)).comp
    (continuous_toProjective e.map e.projection_eq).continuousAt

theorem continuous_relativePotential (hm : 0 < m) (hn : 0 < n) :
    Continuous (e.relativePotential (q := q) f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i, hi⟩ := Projective.cover (toProjective e.map e.projection_eq x)
  obtain ⟨j, hj⟩ := Projective.cover (toProjective f.map f.projection_eq x)
  have hc : ContinuousAt (fun y : ComplexFibre π q =>
      SchemePoint.value (e.relative f i j) y.val) x :=
    (SchemePoint.continuousAt_value _ (e.mem_relative f hn hi)).comp
      continuous_subtypeVal.continuousAt
  have hl := hc.norm.log (norm_ne_zero_iff.mpr (e.relative_ne_zero f hn hi hj))
  refine ((f.continuousAt_fs_lift hj).sub (e.continuousAt_fs_lift hi) |>.add
    (continuousAt_const (y := 2 / ((m : ℝ) * n)) |>.mul hl)).congr ?_
  filter_upwards [(continuous_toProjective e.map e.projection_eq).continuousAt.eventually
    ((open_patch i).eventually_mem hi),
    (continuous_toProjective f.map f.projection_eq).continuousAt.eventually
    ((open_patch j).eventually_mem hj)] with y hyi hyj
  exact (e.relativePotential_eq f hm hn hyi hyj).symm

/-- In a chart defined by a coordinate of maximal modulus the local
weight is bounded by the number of sections. -/
theorem fs_lift_bound (hm : 0 < m) (hi : toProjective e.map e.projection_eq x ∈ patch i)
    (hl : ‖lift i (toProjective e.map e.projection_eq x)‖ ≤ 1) :
    |fsPotential m (lift i (toProjective e.map e.projection_eq x))| ≤ (e.d : ℝ) := by
  let v := lift i (toProjective e.map e.projection_eq x)
  have h₁ : 1 ≤ sectionMass v := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun k => ‖v k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [show v i = 1 from lift_self hi, norm_one, one_pow] at h
    exact h
  have h₂ : sectionMass v ≤ (e.d : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin e.d, (1 : ℝ) := Finset.sum_le_sum fun k _ =>
          pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm v k).trans hl)
      _ = _ := by simp
  change |Real.log (sectionMass v) / m| ≤ _
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos := Real.log_nonneg h₁
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_self hpos hm').trans ((Real.log_le_self (by positivity)).trans h₂)

variable [IsProper π] {s : R}

/-- Li §3.2. No extension of either immersion across the puncture
is needed. At every point choose maximal coordinates in both systems,
then use the pole bounds for the two ratios. -/
theorem relativePotential_bound (hm : 0 < m) (hn : 0 < n) (A : CurveChart s) (hs : p s = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ x : ComplexFibre π (A.chart t), |e.relativePotential f x| ≤ K * logLength t := by
  obtain ⟨C, hC, hc⟩ := e.log_relative_bound f hm hn A hs
  let a : ℝ := 2 / ((m : ℝ) * n)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨(f.d : ℝ) + e.d + a * C, by positivity, ?_⟩
  filter_upwards [hc, tendsto_logLength.eventually (eventually_ge_atTop 1)] with t ht hL
  intro x
  obtain ⟨i, hi, hv⟩ := e.exists_small_lift x
  obtain ⟨j, hj, hw⟩ := f.exists_small_lift x
  rw [e.relativePotential_eq f hm hn hi hj, add_mul, mul_assoc a]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_sub _ _).trans ?_) ?_
  · exact (add_le_add (f.fs_lift_bound hn hj hw) (e.fs_lift_bound hm hi hv)).trans
      (le_mul_of_one_le_right (by positivity) hL)
  · rw [abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (ht x i j hi hj hv hw) ha.le

/-- Dividing the background metric by the base logarithm turns the
preceding bound into a single constant on every small fibre. -/
theorem scaled_relativePotential_bound (hm : 0 < m) (hn : 0 < n)
    (A : CurveChart s) (hs : p s = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ x : ComplexFibre π (A.chart t),
      |e.relativePotential f x / logLength t| ≤ K := by
  obtain ⟨K, hK, hb⟩ := e.relativePotential_bound f hm hn A hs
  refine ⟨K, hK, ?_⟩
  filter_upwards [hb, tendsto_logLength.eventually (eventually_gt_atTop 0)] with t h hL
  intro x
  rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]
  exact h x

end UniformSkoda.Polarization.Sheaf.Embedding
