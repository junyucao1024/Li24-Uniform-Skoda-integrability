module

public import UniformSkoda.Paper.Estimate

/-!
# The constant one-point family over the punctured affine line

A concrete input for Li, Theorem 1.3. The base coordinate is the
polynomial variable. The homogeneous presentation of the projective
zero-space has just one variable and no equations. We compute the
normalized patch ring and the complex fibres directly.
-/

public section
noncomputable section

open Set Polynomial
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.Examples.Point

/-- The chosen coordinate on the affine line. -/
abbrev parameter : ℂ[X] := X

/-- Coordinate ring of the punctured affine line. -/
abbrev Base := Localization.Away parameter

/-- The marked point is evaluation at zero. -/
@[expose] def origin : ComplexPoint ℂ[X] := aeval (0 : ℂ)

theorem smooth_line : Algebra.Smooth ℂ ℂ[X] := ⟨inferInstance, inferInstance⟩

/-- The affine line has differential rank one at every point,
including the marked point. -/
theorem rank_line (q : ComplexPoint ℂ[X]) :
    Module.rankAtStalk Ω[ℂ[X]⁄ℂ] q.prime = 1 := by
  rw [Module.rankAtStalk_eq_of_equiv (KaehlerDifferential.polynomialEquiv ℂ),
    Module.rankAtStalk_self]
  rfl

theorem eval_holomorphic (t : ℂ) :
    ComplexPoint.HolomorphicAt (fun z : ℂ => (aeval z : ComplexPoint ℂ[X])) t := by
  intro P
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | monomial n c =>
    simp only [aeval_monomial]
    exact analyticAt_const.fun_mul (analyticAt_id.fun_pow n)

/-- The analytic coordinate on the entire complex affine line. -/
@[expose] def line : ℂ ≃ₜ ComplexPoint ℂ[X] where
  toFun z := aeval z
  invFun q := q parameter
  left_inv z := aeval_X z
  right_inv _ := Polynomial.algHom_ext (aeval_X _)
  continuous_toFun := continuous_iff_continuousAt.mpr fun z =>
    (eval_holomorphic z).continuousAt
  continuous_invFun := ComplexPoint.continuous_eval _

/-- The regular parameter is exactly the coordinate of the parameter disc. -/
@[expose] def chart : CurveChart parameter where
  chart := line.toOpenPartialHomeomorph
  zero := mem_univ _
  holomorphic z _ := eval_holomorphic z
  parameter z _ := aeval_X z

theorem chart_source : chart.chart.source = univ := rfl

theorem chart_zero : chart.chart 0 = origin := rfl

theorem origin_parameter : origin parameter = 0 := aeval_X _

/-- Projective zero-space over the punctured base, with no equations. -/
@[expose] def family : AlgebraicFamily parameter 1 0 where
  polynomial := Fin.elim0
  degree := Fin.elim0
  homogeneous j := Fin.elim0 j

/-- The only point of projective zero-space is represented by the vector `(1)`. -/
@[expose] def pt : Projective.Point 1 :=
  Projectivization.mk ℂ (1 : Vec 1) one_ne_zero

theorem eq_pt (x : Projective.Point 1) : x = pt := by
  obtain ⟨i, hi⟩ := Projective.cover x
  have he : lift i x = 1 := by
    funext j
    rw [Subsingleton.elim j i, lift_self hi]
    rfl
  exact (mk_lift hi).symm.trans
    ((Projectivization.mk_eq_mk_iff' ℂ _ _ (lift_ne_zero hi) one_ne_zero).mpr
      ⟨1, by rw [one_smul, he]⟩)

theorem fibre_eq (q : ComplexPoint Base) : family.fibre q = {pt} := by
  ext x
  refine ⟨fun _ => eq_pt x, fun _ j => Fin.elim0 j⟩

theorem connected (q : ComplexPoint Base) : IsConnected (family.fibre q) := by
  rw [fibre_eq]
  exact isConnected_singleton

/-- Coordinate ring of a normalized affine patch. -/
abbrev Patch (i : Fin 1) := patchRing family.polynomial i

variable (i : Fin 1)

/-- All relations are consequences of setting the distinguished coordinate to one. -/
theorem patch_ideal :
    patchIdeal family.polynomial i = Ideal.span {MvPolynomial.X i - 1} := by
  have he : range family.polynomial = ∅ := by
    ext P
    constructor
    · rintro ⟨j, rfl⟩
      exact Fin.elim0 j
    · simp
  rw [patchIdeal, he, empty_union]

/-- Restrict a polynomial to the affine representative `(1)`. -/
@[expose] def evalPatch : Patch i →+* Base :=
  Ideal.Quotient.lift _ (MvPolynomial.eval (fun _ => 1)) (by
    change patchIdeal family.polynomial i ≤ RingHom.ker (MvPolynomial.eval (fun _ => 1))
    rw [patch_ideal, Ideal.span_le, singleton_subset_iff]
    change MvPolynomial.eval (fun _ => 1) (MvPolynomial.X i - 1) = (0 : Base)
    rw [map_sub, MvPolynomial.eval_X, map_one, sub_self])

theorem evalPatch_map (r : Base) : evalPatch i (algebraMap Base (Patch i) r) = r := by
  change evalPatch i (Ideal.Quotient.mk _ (MvPolynomial.C r)) = r
  rw [evalPatch, Ideal.Quotient.lift_mk, MvPolynomial.eval_C]

theorem map_evalPatch (r : Patch i) : algebraMap Base (Patch i) (evalPatch i r) = r := by
  have he : (algebraMap Base (Patch i)).comp (MvPolynomial.eval (fun _ => 1)) =
      Ideal.Quotient.mk (patchIdeal family.polynomial i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, MvPolynomial.eval_C]
      rfl
    · intro j
      rw [RingHom.comp_apply, MvPolynomial.eval_X, map_one, Subsingleton.elim j i]
      exact (patchMap_X family.polynomial i).symm
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [evalPatch, Ideal.Quotient.lift_mk]
  exact DFunLike.congr_fun he P

theorem patch_bijective : Function.Bijective (algebraMap Base (Patch i)) :=
  ⟨(show Function.LeftInverse (evalPatch i) _ from evalPatch_map i).injective,
    fun r => ⟨_, map_evalPatch i r⟩⟩

/-- The structure morphism identifies the normalized patch with the original base. -/
@[expose] def patchEquiv : Base ≃ₐ[Base] Patch i :=
  AlgEquiv.ofBijective (Algebra.ofId Base (Patch i)) (patch_bijective i)

theorem smooth : Algebra.Smooth Base (Patch i) :=
  Algebra.Smooth.of_equiv (patchEquiv i)

theorem rank (q : ComplexPoint (Patch i)) :
    Module.rankAtStalk Ω[Patch i⁄Base] q.prime = 0 := by
  let : Subsingleton Ω[Patch i⁄Base] :=
    KaehlerDifferential.subsingleton_of_surjective _ _ (patch_bijective i).surjective
  rw [Module.rankAtStalk_eq_zero_of_subsingleton]
  rfl

end UniformSkoda.Examples.Point
