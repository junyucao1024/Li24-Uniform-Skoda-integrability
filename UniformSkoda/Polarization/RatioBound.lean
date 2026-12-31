module

public import UniformSkoda.Polarization.RatioValue
public import UniformSkoda.Polarization.RatioPole
public import UniformSkoda.Model

/-!
# The logarithmic bound for ratios of linear systems

Li §3.2. For each of the two systems choose a homogeneous coordinate
of maximal modulus. The resulting normalized vectors have norm at most
one. Bound the ratio of the corresponding sections in one chart, and
the inverse in the other. The parameter powers and bounds are chosen
from finitely many pairs, independent of both the point and the fibre.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Set
open Stacks.Ample
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open UniformSkoda.Punctured UniformSkoda.Punctured.ComplexFibre
open scoped Topology

namespace UniformSkoda.Polarization.Sheaf.Embedding

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R} {s : R}
    {Z : Scheme.{0}} {L : Z.Modules} [IsInvertibleModule Z L]
    {π : Z ⟶ (curve p).toScheme} {m n : ℕ}
    (e : Embedding L (complexBase π) m) (f : Embedding L (complexBase π) n)
    {x : ComplexFibre π q} {i : Fin e.d} {j : Fin f.d}

theorem relative_ne_zero (hn : 0 < n) (hi : toProjective e.map e.projection_eq x ∈ patch i)
    (hj : toProjective f.map f.projection_eq x ∈ patch j) :
    SchemePoint.value (e.relative f i j) x.val ≠ 0 := by
  rw [e.value_relative f hn hi]
  exact div_ne_zero (pow_ne_zero _ (f.vector_ne_zero hj)) (pow_ne_zero _ (e.vector_ne_zero hi))

theorem relative_inv (hm : 0 < m) (hn : 0 < n)
    (hi : toProjective e.map e.projection_eq x ∈ patch i)
    (hj : toProjective f.map f.projection_eq x ∈ patch j) :
    SchemePoint.value (f.relative e j i) x.val = (SchemePoint.value (e.relative f i j) x.val)⁻¹ := by
  rw [e.value_relative f hn hi, f.value_relative e hm hj, inv_div]

variable [IsProper π]

/-- A regular ratio on one fixed standard open has finite pole order
uniformly over points with bounded normalized coordinates. -/
theorem relative_pole_bound (hn : 0 < n) (A : CurveChart s) (hs : p s = 0)
    (i : Fin e.d) (j : Fin f.d) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ x : ComplexFibre π (A.chart t), toProjective e.map e.projection_eq x ∈ patch i →
        ‖lift i (toProjective e.map e.projection_eq x)‖ ≤ 1 →
        ‖SchemePoint.value (e.relative f i j) x.val‖ * ‖t‖ ^ k ≤ C := by
  refine section_pole_bound e.map e.projection_eq A hs (e.relative f i j) ?_
  rw [Bundle.Section.locus_pow _ hn, e.locus_sec]

private theorem log_pole {a t : ℂ} {k : ℕ} {C : ℝ}
    (ha : a ≠ 0) (ht : t ≠ 0) (h : ‖a‖ * ‖t‖ ^ k ≤ C) (hC : Real.log C ≤ logLength t) :
    Real.log ‖a‖ ≤ ((k : ℝ) + 1) * logLength t := by
  have hl := (Real.log_le_log (by positivity) h).trans hC
  rw [Real.log_mul (norm_ne_zero_iff.mpr ha) (pow_ne_zero _ (norm_ne_zero_iff.mpr ht)),
    Real.log_pow] at hl
  unfold logLength at *
  linarith

/-- An upper bound requires bounded coordinates only for the system
used in the denominator. -/
theorem log_relative_le (hn : 0 < n) (A : CurveChart s) (hs : p s = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ (x : ComplexFibre π (A.chart t)) (i : Fin e.d) (j : Fin f.d),
        toProjective e.map e.projection_eq x ∈ patch i →
        toProjective f.map f.projection_eq x ∈ patch j →
        ‖lift i (toProjective e.map e.projection_eq x)‖ ≤ 1 →
        Real.log ‖SchemePoint.value (e.relative f i j) x.val‖ ≤ C * logLength t := by
  choose k C _ hb using fun i j => e.relative_pole_bound f hn A hs i j
  obtain ⟨K, hK⟩ := (finite_range (Function.uncurry k)).bddAbove
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  have hc : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i j, Real.log (C i j) ≤ logLength t :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      tendsto_logLength.eventually (eventually_ge_atTop _)
  filter_upwards [self_mem_nhdsWithin, hc, tendsto_logLength.eventually (eventually_ge_atTop 0),
    eventually_all.mpr fun i => eventually_all.mpr (hb i)] with t ht hC hL h
  intro x i j hi hj hv
  have hk : k i j ≤ K := hK (mem_range_self (i,j))
  exact (log_pole (e.relative_ne_zero f hn hi hj) ht (h i j x hi hv) (hC i j)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hk 1) hL)

/-- Li §3.2. On charts with maximal coordinates for both immersions,
the logarithm of the absolute value of the ratio is `O(|log |t||)`. -/
theorem log_relative_bound (hm : 0 < m) (hn : 0 < n) (A : CurveChart s) (hs : p s = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ (x : ComplexFibre π (A.chart t)) (i : Fin e.d) (j : Fin f.d),
        toProjective e.map e.projection_eq x ∈ patch i →
        toProjective f.map f.projection_eq x ∈ patch j →
        ‖lift i (toProjective e.map e.projection_eq x)‖ ≤ 1 →
        ‖lift j (toProjective f.map f.projection_eq x)‖ ≤ 1 →
        |Real.log ‖SchemePoint.value (e.relative f i j) x.val‖| ≤ C * logLength t := by
  obtain ⟨C, hc, h⟩ := e.log_relative_le f hn A hs
  obtain ⟨D, _, h'⟩ := f.log_relative_le e hm A hs
  refine ⟨max C D, lt_max_of_lt_left hc, ?_⟩
  filter_upwards [h, h', tendsto_logLength.eventually (eventually_ge_atTop 0)] with t ht ht' hL
  intro x i j hi hj hv hw
  have hl := ht' x j i hj hi hw
  rw [e.relative_inv f hm hn hi hj, norm_inv, Real.log_inv] at hl
  exact abs_le.mpr ⟨neg_le.mp (hl.trans (mul_le_mul_of_nonneg_right (le_max_right C D) hL)),
    (ht x i j hi hj hv).trans (mul_le_mul_of_nonneg_right (le_max_left C D) hL)⟩

end UniformSkoda.Polarization.Sheaf.Embedding
