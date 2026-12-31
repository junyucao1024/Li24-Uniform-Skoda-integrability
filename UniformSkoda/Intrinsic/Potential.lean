module

public import UniformSkoda.Punctured.ComplexDisc
public import UniformSkoda.Fibre
import UniformSkoda.Forms.FSPoleLog

/-!
# Normalized potentials on the original complex fibre

In Li §1 the potential is a function on the fibre of the given scheme.
The embedding determines the Fubini–Study weight. The analytic discs
are tested by regular functions on the original scheme. For a projective
preimmersion these tests agree with the homogeneous vector tests on
the projective image, including when the potential has poles.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Set
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective UniformSkoda.ProjectiveScheme

namespace UniformSkoda.Punctured.ComplexFibre

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p q : ComplexPoint R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {d : ℕ}
    (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π)

/-- A normalized singular potential on the original complex fibre.
On each standard chart add the local weight of the scaled Fubini–Study
form and test its circle submeans along all intrinsic holomorphic discs. -/
@[expose] def Normalized (m : ℕ) (t : ℂ) (u : ComplexFibre π q → EReal) : Prop :=
  UpperSemicontinuous u ∧ sSup (range u) = 0 ∧
    ∀ U : Set ℂ, IsOpen U → ∀ x : ℂ → ComplexFibre π q, HolomorphicOn x U →
      ∀ i, (∀ z ∈ U, toProjective e he (x z) ∈ patch i) →
        CircleSubmeanOn (fun z => u (x z) +
          ((fsPotential m (lift i (toProjective e he (x z))) / logLength t : ℝ) : EReal)) U

variable {e he} {m : ℕ} {t : ℂ} {u : ComplexFibre π q → EReal} {v : Point d → EReal}

theorem Normalized.nonpos (hu : Normalized e he m t u) (x : ComplexFibre π q) :
    u x ≤ 0 :=
  (le_sSup (mem_range_self x (f := u))).trans_eq hu.2.1

theorem Normalized.nonempty (hu : Normalized e he m t u) : Nonempty (ComplexFibre π q) := by
  by_contra h
  have : IsEmpty (ComplexFibre π q) := not_nonempty_iff.mp h
  have hs := hu.2.1
  rw [range_eq_empty, sSup_empty] at hs
  exact EReal.bot_ne_zero hs

variable (e he)

/-- Restriction to the original fibre along any morphism to projective
space over the complex numbers. -/
theorem normalized_of_projective (hv : Projective.Normalized (projectiveFibre π e q) m t v) :
    Normalized (q := q) e he m t (v ∘ toProjective e he) := by
  refine ⟨upperSemicontinuousOn_univ_iff.mp (hv.1.comp
    (continuous_toProjective e he).continuousOn ?_), ?_, ?_⟩
  · rw [← range_toProjective e he]
    exact fun x _ => mem_range_self x
  · rw [range_comp, range_toProjective]
    exact hv.2.1
  · intro U hU x hx i hi
    refine hv.2.2 U hU (toProjective e he ∘ x) ?_ _ (hx.differentiableOn_lift hU e he hi)
      (fun z hz => ⟨lift_ne_zero (hi z hz), mk_lift (hi z hz)⟩) i
      (fun z hz => lift_self (hi z hz))
    rw [← range_toProjective e he]
    exact fun z _ => mem_range_self (x z)

/-- The zero potential passes the scaled Fubini–Study tests on every
nonempty fibre when the logarithmic length is positive. -/
theorem normalized_zero [Nonempty (ComplexFibre π q)] (hm : 0 < m) (ht : 0 < logLength t) :
    Normalized (q := q) e he m t (fun _ => 0) := by
  apply normalized_of_projective (v := fun _ => 0)
  apply Projective.normalized_zero _ hm ht
  rw [← range_toProjective e he]
  exact range_nonempty _

variable [IsPreimmersion e]

/-- Li §1. Testing on the original fibre is equivalent to testing on the
projective locus. A projective disc in the image lifts to the fibre. In
the chart where one homogeneous coordinate is one, both tests use the
same representative and give exactly the same local correction. -/
theorem normalized_iff_projective :
    Normalized (q := q) e he m t (v ∘ toProjective e he) ↔
      Projective.Normalized (projectiveFibre π e q) m t v := by
  refine ⟨fun hu => ?_, normalized_of_projective e he⟩
  refine ⟨?_, ?_, ?_⟩
  · let H := projectiveHomeomorph (q := q) e he
    have heq : (v ∘ toProjective e he) ∘ H.symm = (projectiveFibre π e q).domRestrict v :=
      funext fun P => congrArg ((projectiveFibre π e q).domRestrict v) (H.apply_symm_apply P)
    exact upperSemicontinuous_restrict_iff.mp (heq ▸ hu.1.comp H.symm.continuous)
  · rw [← range_toProjective e he, ← range_comp]
    exact hu.2.1
  · intro U hU g hg w hw hgw i hi
    have := hu.nonempty
    let x := Function.invFun (toProjective (q := q) e he) ∘ g
    have hx (z) (hz : z ∈ U) : toProjective e he (x z) = g z := by
      apply Function.invFun_eq
      rw [← range_toProjective e he] at hg
      exact hg hz
    have hhol : HolomorphicOn x U := by
      apply HolomorphicOn.of_projective hU e he hw
      intro z hz
      rw [hx z hz]
      exact hgw z hz
    have hpatch (z) (hz : z ∈ U) : toProjective e he (x z) ∈ patch i := by
      obtain ⟨hne, heq⟩ := hgw z hz
      rw [hx z hz, ← heq, mk_mem_patch_iff, hi z hz]
      exact one_ne_zero
    apply (hu.2.2 U hU x hhol i hpatch).congr
    intro z hz
    obtain ⟨hne, heq⟩ := hgw z hz
    simp only [Function.comp_apply, hx z hz, ← heq, lift_mk, hi z hz, inv_one, one_smul]

variable {e he}

/-- Every intrinsic normalized potential has an extension to projective
space satisfying the projective tests on the fibre. Values off the
projective fibre are immaterial and can be chosen to be zero. -/
theorem Normalized.exists_extension (hu : Normalized e he m t u) :
    ∃ v : Point d → EReal, Projective.Normalized (projectiveFibre π e q) m t v ∧
      v ∘ toProjective e he = u := by
  have h := (isEmbedding_toProjective (q := q) e he).injective
  refine ⟨Function.extend (toProjective e he) u (fun _ => 0), ?_, Function.extend_comp h _ _⟩
  rw [← normalized_iff_projective e he, Function.extend_comp h]
  exact hu

end UniformSkoda.Punctured.ComplexFibre
