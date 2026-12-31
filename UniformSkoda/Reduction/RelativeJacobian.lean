module

public import UniformSkoda.Reduction.AlgebraicFamily

/-!
# From relative algebraic derivatives to complex Jacobians

The base coordinate is held fixed along each affine fibre coordinate
line. This identifies the analytic derivative on that line with the
evaluation of the formal partial derivative. Clearing denominators
rescales each row by a nonzero power of the parameter.

The second ingredient is local ideal membership. A polynomial which is
nonzero at the point stays nonzero in a neighbourhood, so the chosen
subsystem cuts out the full zero set there.
-/

public section
noncomputable section

open Set TopologicalSpace MvPolynomial Filter
open scoped Topology ContDiff

namespace UniformSkoda.Reduction

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k c : ℕ}

/-- A formal partial derivative is the derivative of the evaluation
along the corresponding coordinate line. -/
theorem ComplexPoint.hasDerivAt_polynomialPoint (q : ComplexPoint R)
    (w : Fin d → ℂ) (l : Fin d) (P : MvPolynomial (Fin d) R) :
    HasDerivAt (fun t : ℂ => q.polynomialPoint (w + t • Pi.single l 1) P)
      (q.polynomialPoint w (pderiv l P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [ComplexPoint.polynomialPoint_C, pderiv_C, map_zero]
    exact hasDerivAt_const _ _
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X f j hf =>
    have hx : HasDerivAt (fun t : ℂ => q.polynomialPoint (w + t • Pi.single l 1) (X j))
        (q.polynomialPoint w (pderiv l (X j))) 0 := by
      have h := (((hasDerivAt_id (0 : ℂ)).mul_const ((Pi.single l 1 : Fin d → ℂ) j))).const_add (w j)
      by_cases hj : j = l
      · simpa [hj, Pi.single_apply] using h
      · simpa [hj, Pi.single_apply, pderiv_X_of_ne hj] using h
    simpa only [pderiv_mul, map_add, map_mul, zero_smul, add_zero] using hf.fun_mul hx

namespace Projective

theorem Equations.differentiableAt_affineEquation {U : Opens ℂ} (D : Equations U d k)
    (i : Fin d) (j : Fin k) {z : Vec d} (hz : z i ∈ U) :
    DifferentiableAt ℂ (D.affineEquation i j) z := by
  have hh : ContDiff ℂ ω (fun w : Vec d => (w i, Projective.homogeneous i w)) :=
    (contDiff_apply ℂ _ i).prodMk (contDiff_homogeneous i)
  have h := (D.holomorphic j).contDiffAt
    ((U.isOpen.preimage continuous_fst).mem_nhds
      (show (z i, Projective.homogeneous i z) ∈ Prod.fst ⁻¹' (U : Set ℂ) from hz))
  exact (h.comp z hh.contDiffAt).differentiableAt (by simp)

private theorem homogeneous_add_single {i l : Fin d} (hl : l ≠ i) (z : Vec d) (t : ℂ) :
    Projective.homogeneous i (z + t • Pi.single l 1) = Projective.homogeneous i z + t • Pi.single l 1 := by
  ext j
  by_cases hj : j = i
  · simp [hj, homogeneous_self, hl.symm]
  · simp [homogeneous, hj]

namespace AlgebraicFamily

variable (F : AlgebraicFamily s d k) (A : CurveChart s)

theorem affineEquation_eq (i : Fin d) (j : Fin k) {z : Vec d}
    (hz : z i ∈ A.U) (hn : z i ≠ 0) :
    (F.equations A).affineEquation i j z =
      (z i) ^ F.power j * ComplexPoint.polynomialPoint (A.away (z i)) (Projective.homogeneous i z)
        (F.polynomial j) :=
  F.equation A _ hz hn _ _

theorem affineEquation_eq_zero_iff (i : Fin d) (j : Fin k) {z : Vec d}
    (hz : z i ∈ A.U) (hn : z i ≠ 0) :
    (F.equations A).affineEquation i j z = 0 ↔
      ComplexPoint.polynomialPoint (A.away (z i)) (Projective.homogeneous i z) (F.polynomial j) = 0 := by
  rw [F.affineEquation_eq A i j hz hn, mul_eq_zero, or_iff_right (pow_ne_zero _ hn)]

/-- On a fibre direction the derivative of the cleared equation is
exactly the partial derivative of the original polynomial, multiplied
by the power used to clear that equation. -/
theorem fderiv_affineEquation_single {i l : Fin d} (hl : l ≠ i)
    (j : Fin k) {z : Vec d} (hz : z i ∈ A.U) (hn : z i ≠ 0) :
    fderiv ℂ ((F.equations A).affineEquation i j) z (Pi.single l 1) =
      (z i) ^ F.power j * ComplexPoint.polynomialPoint (A.away (z i)) (Projective.homogeneous i z)
        (pderiv l (F.polynomial j)) := by
  let v : Vec d := Pi.single l 1
  let g : ℂ → Vec d := fun t => z + t • v
  have hg : HasDerivAt g v 0 := by
    simpa only [id_eq, one_smul, g] using
      (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z)
  have hg0 : g 0 = z := by simp [g]
  have hd := ((F.equations A).differentiableAt_affineEquation i j hz).hasFDerivAt
  have hc := (show HasFDerivAt ((F.equations A).affineEquation i j)
      (fderiv ℂ ((F.equations A).affineEquation i j) z) (g 0) from hg0.symm ▸ hd).comp_hasDerivAt 0 hg
  apply hc.unique
  have ht := ((A.away (z i)).hasDerivAt_polynomialPoint (Projective.homogeneous i z) l
    (F.polynomial j)).const_mul (z i ^ F.power j)
  apply ht.congr_of_eventuallyEq
  filter_upwards with t
  have hgi : g t i = z i := by simp [g, v, hl.symm]
  change (F.equations A).affineEquation i j (g t) = _
  rw [F.affineEquation_eq A i j (by rw [hgi]; exact hz) (by rw [hgi]; exact hn), hgi,
    show g t = z + t • Pi.single l 1 from rfl, homogeneous_add_single hl]

/-- Relative independence already implies independence in all variables,
including the base direction. -/
theorem linearIndependent_affineEquation {i : Fin d}
    (σ : Fin c ↪ Fin k) {z : Vec d} (hz : z i ∈ A.U) (hn : z i ≠ 0)
    (h : LinearIndependent ℂ (fun a => fun l : {l : Fin d // l ≠ i} =>
      ComplexPoint.polynomialPoint (A.away (z i)) (Projective.homogeneous i z)
        (pderiv l.val (F.polynomial (σ a))))) :
    LinearIndependent ℂ (fun a =>
      fderiv ℂ ((F.equations A).affineEquation i (σ a)) z) := by
  let L : (Vec d →L[ℂ] ℂ) →ₗ[ℂ] ({l : Fin d // l ≠ i} → ℂ) :=
    LinearMap.pi fun l => (ContinuousLinearMap.apply ℂ ℂ (Pi.single l.val 1 : Vec d)).toLinearMap
  let u : Fin c → ℂˣ := fun a => .mk0 (z i ^ F.power (σ a)) (pow_ne_zero _ hn)
  apply LinearIndependent.of_comp L
  have he : L ∘ (fun a => fderiv ℂ ((F.equations A).affineEquation i (σ a)) z) =
      u • (fun a => fun l : {l : Fin d // l ≠ i} =>
        ComplexPoint.polynomialPoint (A.away (z i)) (Projective.homogeneous i z)
          (pderiv l.val (F.polynomial (σ a)))) := by
    funext a l
    exact F.fderiv_affineEquation_single A l.property (σ a) hz hn
  rw [he]
  exact h.units_smul u

/-- Evaluation on a normalized patch varies holomorphically even for
polynomials with localized coefficients, at nonzero parameters. -/
theorem analyticAt_evaluation (i : Fin d)
    (r : MvPolynomial (Fin d) (Localization.Away s))
    {z : Vec d} (hz : z i ∈ A.U) (hn : z i ≠ 0) :
    AnalyticAt ℂ (fun w : Vec d => ComplexPoint.polynomialPoint (A.away (w i))
      (Projective.homogeneous i w) r) z := by
  have h : ComplexPoint.HolomorphicAt (fun w : Vec d => A.away (w i)) z :=
    fun f => (A.holomorphic_away (z i) hz hn f).comp_of_eq
      (ComplexPoint.analyticAt_proj i z) rfl
  exact h.polynomialPoint (v := Projective.homogeneous i)
    (fun l => (ComplexPoint.analyticAt_proj l _).comp_of_eq
      (contDiff_homogeneous i).contDiffAt.analyticAt rfl) r

/-- An algebraic subsystem generating the ideal in a principal
neighbourhood cuts out precisely the same analytic zero set locally. -/
theorem eventually_eq_zero_of_mem_span {i : Fin d}
    (σ : Fin c ↪ Fin k) {z : Vec d} (hz : z i ∈ A.U) (hn : z i ≠ 0)
    (r : MvPolynomial (Fin d) (Localization.Away s))
    (hr : ComplexPoint.polynomialPoint (A.away (z i)) (Projective.homogeneous i z) r ≠ 0)
    (hgen : ∀ j, r * F.polynomial j ∈ Ideal.span (Set.range (F.polynomial ∘ σ) ∪ {X i - 1})) :
    ∀ᶠ w in 𝓝 z, (∀ a, (F.equations A).affineEquation i (σ a) w = 0) →
      ∀ j, (F.equations A).affineEquation i j w = 0 := by
  have hc := (ComplexPoint.analyticAt_proj i z).continuousAt
  filter_upwards [hc.eventually (A.U.isOpen.eventually_mem hz), hc.eventually_ne hn,
    (analyticAt_evaluation A i r hz hn).continuousAt.eventually_ne hr] with w hw hw' hr'
  intro hsel j
  let p := ComplexPoint.polynomialPoint (A.away (w i)) (Projective.homogeneous i w)
  have hI : Ideal.span (Set.range (F.polynomial ∘ σ) ∪ {X i - 1}) ≤ RingHom.ker p.toRingHom := by
    apply Ideal.span_le.mpr
    intro g hg
    change p g = 0
    rcases hg with ⟨a, rfl⟩ | rfl
    · exact (F.affineEquation_eq_zero_iff A i (σ a) hw hw').mp (hsel a)
    · rw [map_sub, map_one]
      exact sub_eq_zero.mpr ((ComplexPoint.polynomialPoint_X _ _ i).trans (homogeneous_self i w))
  have he : p (r * F.polynomial j) = 0 := hI (hgen j)
  rw [map_mul, mul_eq_zero] at he
  exact (F.affineEquation_eq_zero_iff A i j hw hw').mpr (he.resolve_left hr')

/-- The relative algebraic Jacobian criterion suffices for the
analytic regularity input of the embedded resolution theorem. -/
theorem jacobianCondition (h : F.Submersive c) : (F.equations A).JacobianCondition c := by
  intro x hx
  obtain ⟨i, hi⟩ := Projective.cover (point x)
  let z := affine i x.val
  have hz : z i ∈ A.U := by rw [show z i = parameter x from affine_base i x.val]; exact parameter_mem x
  have hn : z i ≠ 0 := by rw [show z i = parameter x from affine_base i x.val]; exact hx.2
  have hzero (j : Fin k) : ComplexPoint.polynomialPoint (A.away (z i))
      (Projective.homogeneous i z) (F.polynomial j) = 0 := by
    apply (F.affineEquation_eq_zero_iff A i j hz hn).mp
    change (F.equations A).polynomial j (z i, Projective.homogeneous i z) = 0
    rw [show z i = parameter x from affine_base i x.val,
      show Projective.homogeneous i z = lift i (point x) from homogeneous_affine (x := x.val) hi,
      lift, (F.equations A).homogeneous _ _ (parameter_mem x), hx.1 j, mul_zero]
  obtain ⟨σ, hli, r, hr, hgen⟩ := h _ i _ (homogeneous_self i z) hzero
  exact ⟨i, hi, σ, F.linearIndependent_affineEquation A σ hz hn hli,
    F.eventually_eq_zero_of_mem_span A σ hz hn r hr hgen⟩

end AlgebraicFamily

end Projective

end UniformSkoda.Reduction
