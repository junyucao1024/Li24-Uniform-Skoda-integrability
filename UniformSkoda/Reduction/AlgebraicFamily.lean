module

public import UniformSkoda.Reduction.PolynomialFamily
public import UniformSkoda.Reduction.SmoothCurve
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Homogeneous equations on a punctured smooth affine curve

For a regular parameter `s` the principal open `D(s)` is contained in the
curve with its marked point removed. The original projective equations
are over the coordinate ring of that open. On the analytic chart the
base point is uniquely determined by the value of `s`.

Clearing the denominators gives ordinary equations on the affine curve.
Their complex zero sets over the punctured chart agree with the original
ones. The result places no restrictions on the added central fibre.
-/

public section
noncomputable section

open Set TopologicalSpace MvPolynomial KaehlerDifferential Filter
open scoped Topology

namespace UniformSkoda.Reduction

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k : ℕ}

/-- An analytic chart centred at the origin, inverse to a regular
function on the affine curve. -/
structure CurveChart (s : R) where
  chart : OpenPartialHomeomorph ℂ (ComplexPoint R)
  zero : 0 ∈ chart.source
  holomorphic : ∀ z ∈ chart.source, ComplexPoint.HolomorphicAt (chart : ℂ → ComplexPoint R) z
  parameter : ∀ z ∈ chart.source, chart z s = z

namespace CurveChart

theorem exists_of_smooth [Algebra.Smooth ℂ R] (p : ComplexPoint R)
    (hd : Module.rankAtStalk Ω[R⁄ℂ] p.prime = 1) :
    ∃ (s : R) (A : CurveChart s), A.chart 0 = p ∧ p s = 0 := by
  obtain ⟨s, a, ha, hp, hs, hh, hv, -⟩ := ComplexPoint.exists_regular_parameter p hd
  exact ⟨s, ⟨a, ha, hh, hv⟩, hp, hs⟩

variable (A : CurveChart s)

/-- The open domain of the base coordinate. -/
@[expose] def U : Opens ℂ := ⟨A.chart.source, A.chart.open_source⟩

theorem symm_eq {q : ComplexPoint R} (hq : q ∈ A.chart.target) :
    A.chart.symm q = q s := by
  rw [← A.parameter _ (A.chart.map_target hq), A.chart.right_inv hq]

theorem exists_away :
    ∃ b : ℂ → ComplexPoint (Localization.Away s),
      ∀ z ∈ A.U, z ≠ 0 → ComplexPoint.restrict R (b z) = A.chart z := by
  obtain ⟨z, hz, hn⟩ : ∃ z ∈ A.U, z ≠ 0 := by
    obtain ⟨z, hn, hz⟩ := Filter.nonempty_of_mem
      (inter_mem_nhdsWithin _ (A.U.isOpen.mem_nhds A.zero) :
        {0}ᶜ ∩ (A.U : Set ℂ) ∈ 𝓝[≠] (0 : ℂ))
    exact ⟨z, hz, hn⟩
  obtain ⟨e, he, _, hei⟩ :=
    ComplexPoint.exists_away_chart s (A.chart z) (by rw [A.parameter _ hz]; exact hn)
  refine ⟨e ∘ A.chart, fun t ht ht' => ?_⟩
  rw [Function.comp_apply, ← hei]
  exact e.left_inv (by rw [he]; exact show A.chart t s ≠ 0 by rw [A.parameter _ ht]; exact ht')

/-- Evaluation on the punctured algebraic curve. Its values outside
`A.U ∖ {0}` are immaterial. -/
def away : ℂ → ComplexPoint (Localization.Away s) := A.exists_away.choose

theorem restrict_away (z : ℂ) (hz : z ∈ A.U) (hn : z ≠ 0) :
    ComplexPoint.restrict R (A.away z) = A.chart z := A.exists_away.choose_spec z hz hn

theorem away_parameter (z : ℂ) (hz : z ∈ A.U) (hn : z ≠ 0) :
    A.away z (algebraMap R (Localization.Away s) s) = z := by
  rw [← ComplexPoint.restrict_apply, A.restrict_away z hz hn, A.parameter z hz]

theorem holomorphic_away (z : ℂ) (hz : z ∈ A.U) (hn : z ≠ 0) :
    ComplexPoint.HolomorphicAt A.away z := by
  apply ComplexPoint.holomorphicAt_away s (A.holomorphic _ hz)
  filter_upwards [A.U.isOpen.eventually_mem hz, eventually_ne_nhds hn] with t ht ht'
  exact A.restrict_away t ht ht'

end CurveChart

namespace Projective

/-- A finite homogeneous presentation over the punctured base. -/
structure AlgebraicFamily (s : R) (d k : ℕ) where
  polynomial : Fin k → MvPolynomial (Fin d) (Localization.Away s)
  degree : Fin k → ℕ
  homogeneous : ∀ j, (polynomial j).IsHomogeneous (degree j)

namespace AlgebraicFamily

variable (F : AlgebraicFamily s d k)

omit [Algebra ℂ R] in
theorem exists_numerator :
    ∃ (Q : Fin k → MvPolynomial (Fin d) R) (n : Fin k → ℕ),
      (∀ j, (Q j).IsHomogeneous (F.degree j)) ∧
      ∀ j, MvPolynomial.map (algebraMap R (Localization.Away s)) (Q j) =
        F.polynomial j * C (algebraMap R (Localization.Away s) s ^ n j) := by
  choose Q n hQ he using fun j =>
    ComplexPoint.exists_homogeneous_numerator s (F.polynomial j) (F.homogeneous j)
  exact ⟨Q, n, hQ, he⟩

/-- Chosen homogeneous numerators in the original affine ring. -/
def numerator : Fin k → MvPolynomial (Fin d) R := F.exists_numerator.choose

/-- The exponent of the denominator in each chosen expression. -/
def power : Fin k → ℕ := F.exists_numerator.choose_spec.choose

omit [Algebra ℂ R] in
theorem homogeneous_numerator (j : Fin k) : (F.numerator j).IsHomogeneous (F.degree j) :=
  F.exists_numerator.choose_spec.choose_spec.1 j

omit [Algebra ℂ R] in
theorem map_numerator (j : Fin k) :
    MvPolynomial.map (algebraMap R (Localization.Away s)) (F.numerator j) =
      F.polynomial j * C (algebraMap R (Localization.Away s) s ^ F.power j) :=
  F.exists_numerator.choose_spec.choose_spec.2 j

variable (A : CurveChart s)

/-- The associated holomorphic equations over the entire chart, including
the centre. -/
abbrev equations : Equations A.U d k :=
  Equations.ofPolynomials A.chart A.holomorphic F.numerator F.homogeneous_numerator

theorem equation (z : ℂ) (hz : z ∈ A.U) (hn : z ≠ 0) (j : Fin k) (w : Vec d) :
    (F.equations A).polynomial j (z, w) =
      z ^ F.power j * ComplexPoint.polynomialPoint (A.away z) w (F.polynomial j) := by
  change ComplexPoint.polynomialPoint (A.chart z) w _ = _
  rw [← A.restrict_away _ hz hn, ← ComplexPoint.polynomialPoint_map, F.map_numerator j,
    map_mul, ComplexPoint.polynomialPoint_C, map_pow, A.away_parameter z hz hn, mul_comm]

/-- The given family over the punctured complex chart, evaluated using
the original equations. -/
@[expose] def punctured : Set (bundle A.U d) :=
  {x | parameter x ≠ 0 ∧ ∀ j, ComplexPoint.polynomialPoint
    (A.away (parameter x)) (point x).rep (F.polynomial j) = 0}

theorem punctured_eq : (F.equations A).punctured = F.punctured A := by
  ext x
  change ((∀ j, (F.equations A).polynomial j (parameter x, (point x).rep) = 0) ∧
    parameter x ≠ 0) ↔ parameter x ≠ 0 ∧ _
  rw [and_comm]
  apply and_congr_right
  intro hn
  apply forall_congr'
  intro j
  rw [F.equation A _ (parameter_mem x) hn, mul_eq_zero, or_iff_right (pow_ne_zero _ hn)]

/-- Algebraic Jacobian criterion on the normalized affine patches.
At a point with `wᵢ = 1`, the selected equations have independent
relative differentials. They generate the whole ideal after shrinking
by a polynomial nonzero at that point. -/
@[expose] def Submersive (c : ℕ) : Prop :=
  ∀ (q : ComplexPoint (Localization.Away s)) (i : Fin d) (w : Vec d), w i = 1 →
    (∀ j, ComplexPoint.polynomialPoint q w (F.polynomial j) = 0) →
    ∃ σ : Fin c ↪ Fin k,
      LinearIndependent ℂ (fun a => fun l : {l : Fin d // l ≠ i} =>
        ComplexPoint.polynomialPoint q w (MvPolynomial.pderiv l.val (F.polynomial (σ a)))) ∧
      ∃ r : MvPolynomial (Fin d) (Localization.Away s),
        ComplexPoint.polynomialPoint q w r ≠ 0 ∧
        ∀ j, r * F.polynomial j ∈ Ideal.span (Set.range (F.polynomial ∘ σ) ∪ {X i - 1})

end AlgebraicFamily

end Projective

end UniformSkoda.Reduction
