module

public import UniformSkoda.Toroidal.Euler

/-!
# Smoothness and transverse boundary equations after base change
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Toroidal

open scoped ContDiff

variable {r M : ℕ} {w : Weight r} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The vanishing equations are a subset of local parameters. No
independence is imposed on the equations that are units at x. -/
structure Transverse (f : E → Tuple r) (x : E) : Prop where
  hol : AnalyticAt ℂ f x
  onto : ∀ h : Tuple r, ∃ a : E, ∀ i, f x i = 0 → fderiv ℂ f x a i = h i

namespace Cells

variable (D : Cells w M) (s : D.tops)

abbrev Active (y : D.Affine s) := {i // y i = 0}

@[expose] def restrictZero (y : D.Affine s) : D.Affine s →L[ℂ] (D.Active s y → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.val

@[simp] theorem restrict_apply (y b : D.Affine s) (i : D.Active s y) :
    D.restrictZero s y b i = b i.val := rfl

/-- Include the boundary coordinates themselves among the equations.
The rank assertion gives both smoothness and normal crossings. -/
@[expose] def constraints (f : E → Tuple r) (y : D.Affine s) (z : E × D.Affine s) :
    Tuple r × (D.Active s y → ℂ) := (f z.1 - D.project s z.2,D.restrictZero s y z.2)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem constraints_zero {x : E} {f : E → Tuple r} {y : D.Affine s}
    (he : f x = D.project s y) : D.constraints s f y (x,y) = 0 := by
  apply Prod.ext
  · exact sub_eq_zero.mpr he
  exact funext fun i => i.property

theorem analytic_constraints {x : E} {f : E → Tuple r} (hf : AnalyticAt ℂ f x)
    (y : D.Affine s) : AnalyticAt ℂ (D.constraints s f y) (x,y) := by
  apply ContDiffAt.analyticAt
  exact ((hf.contDiffAt.comp (x,y) contDiffAt_fst).sub
    ((D.analytic_project s y).contDiffAt.comp (x,y) contDiffAt_snd)).prodMk
    ((D.restrictZero s y).contDiff.contDiffAt.comp (x,y) contDiffAt_snd)

theorem constraints_deriv {x : E} {f : E → Tuple r} (hf : AnalyticAt ℂ f x)
    (y : D.Affine s) (v : E × D.Affine s) :
    fderiv ℂ (D.constraints s f y) (x,y) v =
      (fderiv ℂ f x v.1 - fderiv ℂ (D.project s) y v.2,D.restrictZero s y v.2) := by
  have h₁ := (hf.differentiableAt.hasFDerivAt.comp (x,y) hasFDerivAt_fst).fun_sub
    ((D.analytic_project s y).differentiableAt.hasFDerivAt.comp (x,y) hasFDerivAt_snd)
  have h₂ := (D.restrictZero s y).hasFDerivAt.comp (x,y) hasFDerivAt_snd
  exact congrArg (fun L : E × D.Affine s →L[ℂ] _ => L v) (h₁.prodMk h₂).fderiv

theorem rank {x : E} {f : E → Tuple r} (hf : Transverse f x) {y : D.Affine s}
    (he : f x = D.project s y) :
    Function.Surjective (fderiv ℂ (D.constraints s f y) (x,y)) := by
  rintro ⟨v,c⟩
  let b : D.Affine s := Function.extend Subtype.val c 0
  let P := fderiv ℂ (D.project s) y
  obtain ⟨a,ha⟩ := hf.onto (v + P b)
  let d := fderiv ℂ f x a - (v + P b)
  have hd : ∀ i, D.project s y i = 0 → d i = 0 := by
    rw [← he]
    exact fun i hi => sub_eq_zero.mpr (ha i hi)
  obtain ⟨e,hzero,he'⟩ := D.tangent_lift s y d hd
  refine ⟨(a,b+e),?_⟩
  rw [D.constraints_deriv s hf.hol]
  apply Prod.ext
  · change fderiv ℂ f x a - P (b + e) = v
    rw [map_add,show P e = d from he']
    unfold d
    abel
  ext i
  change b i.val + e i.val = c i
  rw [hzero i.val i.property,add_zero]
  exact Subtype.val_injective.extend_apply c _ i

end Cells

end UniformSkoda.Toroidal
