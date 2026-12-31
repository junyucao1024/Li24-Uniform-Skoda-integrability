module

public import UniformSkoda.Forms.AlgebraPullback
public import UniformSkoda.Forms.FullRankEvaluation
public import UniformSkoda.Reduction.AlgebraicFamily

/-!
# Projective affine expressions for the top form

Li §1, equations (1)–(2), and §3.1. Evaluating regular functions on the
normalized homogeneous lift gives analytic numerators on each ambient
patch, even across the central fibre. Over a nonzero parameter, this
evaluation factors through the localized affine coordinate ring. Its
derivatives along an analytic parametrization are tangent derivations.
A generator of the top exterior power therefore gives a nowhere-zero
analytic coefficient in every such parametrization.
-/

public section
noncomputable section

open Set Filter MvPolynomial
open scoped Topology ContDiff Manifold

namespace UniformSkoda.Reduction.Projective

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R}
    {d k n p q : ℕ} (A : CurveChart s)

/-- Evaluate ambient polynomials using the base chart and the normalized
lift in the projective patch with distinguished coordinate `i`. -/
@[expose] def patchEv (i : Fin d) (x : bundle A.U d) : ComplexPoint (MvPolynomial (Fin d) R) :=
  ComplexPoint.polynomialPoint (A.chart (parameter x)) (lift i (point x))

@[simp]
theorem patchEv_parameter (i : Fin d) (x : bundle A.U d) :
    patchEv A i x (C s) = parameter x := by
  rw [patchEv, ComplexPoint.polynomialPoint_C, A.parameter _ (parameter_mem x)]

@[simp]
theorem patchEv_X (i j : Fin d) (x : bundle A.U d) :
    patchEv A i x (X j) = lift i (point x) j :=
  ComplexPoint.polynomialPoint_X _ _ _

theorem contMDiffOn_patchEv (i : Fin d) (r : MvPolynomial (Fin d) R) :
    ContMDiffOn 𝓘(ℂ, Vec d) 𝓘(ℂ) ω (fun x => patchEv A i x r) (affineOpen A.U i) := by
  have hd : ContDiffOn ℂ ω (fun z : ℂ × Vec d =>
      ComplexPoint.polynomialPoint (A.chart z.1) z.2 r) (Prod.fst ⁻¹' (A.U : Set ℂ)) := by
    intro z hz
    have h : ComplexPoint.HolomorphicAt (fun w : ℂ × Vec d => A.chart w.1) z := fun a =>
      (A.holomorphic z.1 hz a).comp_of_eq (analyticAt_fst (p := z)) rfl
    have h' := h.polynomialPoint (v := fun w => w.2)
      (fun j => (ComplexPoint.analyticAt_proj j z.2).comp_of_eq (analyticAt_snd (p := z)) rfl)
    exact (h' r).contDiffAt.contDiffWithinAt
  exact hd.contMDiffOn.comp ((contMDiff_parameter A.U d).contMDiffOn.prodMk_space
    (contMDiffOn_homogeneousLift A.U i)) (fun x _ => parameter_mem x)

theorem analytic_patch_a (i : Fin d) (P : AlgebraicPatch (MvPolynomial (Fin d) R) n)
    (j : Fin P.r) :
    ContMDiffOn 𝓘(ℂ, Vec d) 𝓘(ℂ) ω ((P.toFormPatch (patchEv A i)).a j) (affineOpen A.U i) :=
  contMDiffOn_patchEv A i (P.a j)

theorem analytic_patch_coord (i : Fin d) (P : AlgebraicPatch (MvPolynomial (Fin d) R) n)
    (j : Fin P.r) :
    ContMDiffOn 𝓘(ℂ, Vec d) 𝓘(ℂ, Fin n → ℂ) ω
      ((P.toFormPatch (patchEv A i)).coord j) (affineOpen A.U i) :=
  contMDiffOn_pi_module_iff.mpr fun l => contMDiffOn_patchEv A i (P.coord j l)

theorem differentiableAt_patchEv (i : Fin d) {S : Set (bundle A.U d)}
    {f : Ambient p q → S} {w : Ambient p q} (hf : ParametrizesAt (bundle A.U d) f w)
    (hi : point (f w).val ∈ patch i) (r : MvPolynomial (Fin d) R) :
    DifferentiableAt ℂ (fun z => patchEv A i (f z).val r) w := by
  have ha := (contMDiffOn_patchEv A i r).contMDiffAt
    ((affineOpen A.U i).isOpen.mem_nhds (show (f w).val ∈ affineOpen A.U i from hi))
  exact (contMDiffAt_iff_contDiffAt.mp (ha.comp w hf.1)).analyticAt.differentiableAt

variable (Q : Fin k → MvPolynomial (Fin d) R) {b : Fin k → ℕ}
    (hb : ∀ j, (Q j).IsHomogeneous (b j)) (i : Fin d)

local notation "S₀" =>
  Equations.zeroLocus (Equations.ofPolynomials (U := A.U) A.chart A.holomorphic Q hb)
local notation "L" => Localization.Away (patchParameter Q i s)

/-- Over the puncture the regular functions factor through the
localized quotient. This is a statement at a single complex point. -/
theorem exists_patchEv_away (y : S₀) (ht : parameter y.val ≠ 0)
    (hi : point y.val ∈ patch i) :
    ∃ x : ComplexPoint L, ∀ r, x (algebraMap (patchRing Q i) L (patchMap Q i r)) =
      patchEv A i y.val r := by
  obtain ⟨x, hx, -⟩ := Equations.exists_patchPoint_away (U := A.U) A.chart A.holomorphic
    Q hb y.property hi s (by rw [A.parameter _ (parameter_mem y.val)]; exact ht)
  refine ⟨x, fun r => ?_⟩
  rw [← ComplexPoint.restrict_apply, hx]
  exact Equations.patchPoint_map (U := A.U) A.chart A.holomorphic Q hb y.property hi r

/-- The ordered tangent frame of a parametrization on a punctured
affine patch and the point at which it is evaluated. -/
theorem exists_patch_tangentFrame (h : p + q + 1 = n) (f : Ambient p q → S₀)
    {w : Ambient p q} (hf : ParametrizesAt (bundle A.U d) f w)
    (ht : parameter (f w).val ≠ 0) (hi : point (f w).val ∈ patch i) :
    ∃ (x : ComplexPoint L) (v : Fin n → TangentDerivation x),
      (∀ r, x (algebraMap (patchRing Q i) L (patchMap Q i r)) = patchEv A i (f w).val r) ∧
      (∀ r j, v j (algebraMap (patchRing Q i) L (patchMap Q i r)) =
        fderiv ℂ (fun z => patchEv A i (f z).val r) w (ambientBasis h j)) ∧
      x (algebraMap (patchRing Q i) L (patchParameter Q i s)) = parameter (f w).val := by
  have hp : ∀ᶠ z in 𝓝 w, ∃ x : ComplexPoint L, ∀ r,
      x (algebraMap (patchRing Q i) L (patchMap Q i r)) = patchEv A i (f z).val r := by
    have hc := (contMDiff_parameter A.U d _).continuousAt.comp hf.1.continuousAt
    filter_upwards [hc.eventually (eventually_ne_nhds ht),
      hf.1.continuousAt.eventually ((affineOpen A.U i).isOpen.eventually_mem hi)] with z hzt hzi
    exact exists_patchEv_away A Q hb i (f z) hzt hzi
  obtain ⟨x, v, hx, hv⟩ := exists_tangentFrame (S := L) h (patchParameter Q i s)
    (patchMap Q i) (patchMap_surjective Q i) (patchEv A i) (Subtype.val ∘ f)
    (differentiableAt_patchEv A i hf hi) hp
  exact ⟨x, v, hx, hv, (hx (C s)).trans (patchEv_parameter A i _)⟩

/-- A generator of the algebraic canonical module gives a nonzero
coefficient in every parametrization of the smooth punctured family. -/
theorem patch_coefficient_ne_zero (P : AlgebraicPatch (MvPolynomial (Fin d) R) n)
    (hη : Submodule.span L {P.value (S := L) (patchParameter Q i s) (patchMap Q i)} = ⊤)
    (h : p + q + 1 = n) (f : Ambient p q → S₀) {w : Ambient p q}
    (hf : ParametrizesAt (bundle A.U d) f w)
    (ht : parameter (f w).val ≠ 0) (hi : point (f w).val ∈ patch i) :
    (P.toFormPatch (patchEv A i)).coefficient parameter h (Subtype.val ∘ f) w ≠ 0 := by
  obtain ⟨x, v, hx, hv, hs⟩ := exists_patch_tangentFrame A Q hb i h f hf ht hi
  rw [P.coefficient_eq_eval h (patchParameter Q i s) (patchMap Q i) (patchEv A i)
    parameter (Subtype.val ∘ f) (differentiableAt_patchEv A i hf hi) x v hx hv hs]
  exact evalDifferential_affine_ne_zero h hf hi A.chart s A.parameter Q x v hv hη

/-- The local version only requires generation in the stalk at the
point of evaluation. The auxiliary multiplier is a unit in that stalk. -/
theorem patch_coefficient_ne_zero_of_local (P : AlgebraicPatch (MvPolynomial (Fin d) R) n)
    (h : p + q + 1 = n) (f : Ambient p q → S₀) {w : Ambient p q}
    (hf : ParametrizesAt (bundle A.U d) f w)
    (ht : parameter (f w).val ≠ 0) (hi : point (f w).val ∈ patch i)
    (hη : ∀ x : ComplexPoint L,
      (∀ r, x (algebraMap (patchRing Q i) L (patchMap Q i r)) = patchEv A i (f w).val r) →
      ∀ ζ : ⋀[L]^n Ω[L⁄ℂ], ∃ a b : L, x b ≠ 0 ∧
        b • ζ = a • P.value (S := L) (patchParameter Q i s) (patchMap Q i)) :
    (P.toFormPatch (patchEv A i)).coefficient parameter h (Subtype.val ∘ f) w ≠ 0 := by
  obtain ⟨x, v, hx, hv, hs⟩ := exists_patch_tangentFrame A Q hb i h f hf ht hi
  rw [P.coefficient_eq_eval h (patchParameter Q i s) (patchMap Q i) (patchEv A i)
    parameter (Subtype.val ∘ f) (differentiableAt_patchEv A i hf hi) x v hx hv hs]
  exact evalDifferential_affine_ne_zero_of_local h hf hi A.chart s A.parameter Q x v hv (hη x hx)

/-- Independence of the chosen expression within a fixed patch,
including the choice of denominator used for the top form. -/
theorem patch_coefficient_eq (P P' : AlgebraicPatch (MvPolynomial (Fin d) R) n)
    (he : P.value (S := L) (patchParameter Q i s) (patchMap Q i) =
      P'.value (S := L) (patchParameter Q i s) (patchMap Q i))
    (h : p + q + 1 = n) (f : Ambient p q → S₀) {w : Ambient p q}
    (hf : ParametrizesAt (bundle A.U d) f w)
    (ht : parameter (f w).val ≠ 0) (hi : point (f w).val ∈ patch i) :
    (P.toFormPatch (patchEv A i)).coefficient parameter h (Subtype.val ∘ f) w =
      (P'.toFormPatch (patchEv A i)).coefficient parameter h (Subtype.val ∘ f) w := by
  obtain ⟨x, v, hx, hv, hs⟩ := exists_patch_tangentFrame A Q hb i h f hf ht hi
  have H (D : AlgebraicPatch (MvPolynomial (Fin d) R) n) :=
    D.coefficient_eq_eval h (patchParameter Q i s) (patchMap Q i) (patchEv A i)
      parameter (Subtype.val ∘ f) (differentiableAt_patchEv A i hf hi) x v hx hv hs
  rw [H P, H P', he]

end UniformSkoda.Reduction.Projective
