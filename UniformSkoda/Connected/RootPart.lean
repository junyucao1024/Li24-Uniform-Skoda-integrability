module

public import UniformSkoda.Connected.RootGrowth
public import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

/-!
# A separation of roots gives polynomial factors

At a simple root the implicit function theorem continues the root
analytically. Once all the roots are followed in this way, the degree
prevents any other roots from appearing. A clopen selection therefore
has an analytic product along each line away from the discriminant.
-/

public section
noncomputable section

open Set Filter Polynomial
open scoped Topology
open UniformSkoda.Reduction

namespace UniformSkoda.Connected

variable {ι : Type} {P : Polynomial (MvPolynomial ι ℂ)} {D : MvPolynomial ι ℂ}
    {S : Set ((ι → ℂ) × ℂ)}

/-- The membership test is locally constant on the part of the
hypersurface over D ≠ 0, in the ordinary complex topology. -/
@[expose] def Selection (P : Polynomial (MvPolynomial ι ℂ)) (D : MvPolynomial ι ℂ)
    (S : Set ((ι → ℂ) × ℂ)) : Prop :=
  ∀ x, MvPolynomial.eval x D ≠ 0 → ∀ r, (specialize P x).IsRoot r →
    ∀ᶠ y in 𝓝 (x, r), (specialize P y.1).IsRoot y.2 → (y ∈ S ↔ (x, r) ∈ S)

theorem Selection.compl (h : Selection P D S) : Selection P D Sᶜ := by
  intro x hx r hr
  filter_upwards [h x hx r hr] with y hy he
  exact not_congr (hy he)

theorem card_rootsAt (h : P.Monic) {x : ι → ℂ} (hs : (specialize P x).Separable) :
    (rootsAt P x).card = P.natDegree := by
  rw [rootsAt, Multiset.toFinset_card_of_nodup (nodup_roots hs),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, specialize, h.natDegree_map]

private theorem root_branch {x v : ι → ℂ} {z r : ℂ}
    (hs : (specialize P (x + z • v)).Separable)
    (hr : (specialize P (x + z • v)).IsRoot r) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z = r ∧
      ∀ᶠ w in 𝓝 z, (specialize P (x + w • v)).IsRoot (g w) := by
  let F (p : ℂ × ℂ) := (specialize P (x + p.1 • v)).eval p.2
  have hF : AnalyticAt ℂ F (z, r) := by
    let a : ℂ → ComplexPoint (MvPolynomial ι ℂ) := fun w => MvPolynomial.aeval (x + w • v)
    have ha : ComplexPoint.HolomorphicAt a z := by
      intro Q
      have he : (fun w => a w Q) = fun w => (linePoly x v Q).eval w := by
        ext w
        rw [eval_linePoly, ← MvPolynomial.aeval_eq_eval]
      rw [he]
      exact (show Differentiable ℂ (fun w => (linePoly x v Q).eval w) from
        fun w => ((linePoly x v Q).hasDerivAt w).differentiableAt).analyticAt z
    have he : F = fun p : ℂ × ℂ => P.eval₂ (a p.1).toRingHom p.2 := by
      ext p
      have hav : (a p.1).toRingHom = MvPolynomial.eval (x + p.1 • v) := by
        apply RingHom.ext
        intro Q
        exact congrFun (MvPolynomial.aeval_eq_eval (x + p.1 • v)) Q
      rw [hav, eval₂_eq_eval_map]
      rfl
    rw [he]
    exact ha.eval₂_pair P r
  have hn : (specialize P (x + z • v)).derivative.eval r ≠ 0 := by
    intro he
    obtain ⟨a, b, hab⟩ := (separable_def' _).mp hs
    have h := congrArg (eval r) hab
    rw [eval_add, eval_mul, eval_mul, hr, he, mul_zero, mul_zero, add_zero, eval_one] at h
    exact zero_ne_one h
  obtain ⟨g, hg, he, hu, _⟩ := holomorphic_implicit hF hr
    ((specialize P (x + z • v)).hasDerivAt r) hn
  exact ⟨g, hg, he, hu⟩

private theorem eventually_roots (h : P.Monic) {x v : ι → ℂ} {z : ℂ}
    (hs : (specialize P (x + z • v)).Separable)
    (g : ℂ → ℂ → ℂ)
    (h₁ : ∀ r ∈ rootsAt P (x + z • v), AnalyticAt ℂ (g r) z)
    (h₂ : ∀ r ∈ rootsAt P (x + z • v), g r z = r)
    (h₃ : ∀ r ∈ rootsAt P (x + z • v), ∀ᶠ w in 𝓝 z,
      (specialize P (x + w • v)).IsRoot (g r w)) :
    ∀ᶠ w in 𝓝 z, let s := rootsAt P (x + z • v)
      let G := fun r => g r w
      InjOn G s ∧ s.image G = rootsAt P (x + w • v) := by
  let s := rootsAt P (x + z • v)
  have hi : ∀ᶠ w in 𝓝 z, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i w ≠ g j w := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => ?_
    by_cases he : i = j
    · simp [he]
    have hn : g i z ≠ g j z := by rwa [h₂ i hi, h₂ j hj]
    filter_upwards [((h₁ i hi).continuousAt.sub (h₁ j hj).continuousAt).eventually_ne
      (sub_ne_zero.mpr hn)] with w hw _
    exact sub_ne_zero.mp hw
  filter_upwards [hi, (eventually_all_finset _).mpr h₃] with w hw hw'
  have hin : InjOn (fun r => g r w) s := by
    intro i hi j hj hij
    exact of_not_not fun hn => hw i hi j hj hn hij
  refine ⟨hin, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact (mem_rootsAt h).mpr (hw' i hi)
  · rw [Finset.card_image_iff.mpr hin, card_rootsAt h hs]
    exact card_rootsAt_le h _

theorem Selection.analytic_part (hS : Selection P D S) (h : P.Monic)
    {x v : ι → ℂ} {z : ℂ} (hz : MvPolynomial.eval (x + z • v) D ≠ 0)
    (hs : (specialize P (x + z • v)).Separable) (a b : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => part P S (x + w • v) (a + w * b)) z := by
  classical
  let s := rootsAt P (x + z • v)
  choose! g h₁ h₂ h₃ using fun r (hr : r ∈ s) => root_branch hs ((mem_rootsAt h).mp hr)
  let G (r w : ℂ) := if (x + z • v, r) ∈ S then a + w * b - g r w else 1
  have hh : AnalyticAt ℂ (fun w => ∏ r ∈ s, G r w) z := by
    refine s.analyticAt_fun_prod (f := G) fun r hr => ?_
    by_cases hmem : (x + z • v, r) ∈ S
    · simp only [G, hmem, ↓reduceIte]
      exact (analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)).fun_sub (h₁ r hr)
    · simp only [G, hmem, ↓reduceIte]
      exact analyticAt_const
  have hc : ∀ᶠ w in 𝓝 z, ∀ r ∈ s, (x + w • v, g r w) ∈ S ↔ (x + z • v, r) ∈ S := by
    refine (eventually_all_finset _).mpr fun r hr => ?_
    have ht : Tendsto (fun w : ℂ => (x + w • v, g r w)) (𝓝 z) (𝓝 (x + z • v, r)) := by
      have he : ContinuousAt (fun w : ℂ => x + w • v) z := by fun_prop
      have he' := (h₁ r hr).continuousAt.tendsto
      rw [h₂ r hr] at he'
      exact he.tendsto.prodMk_nhds he'
    filter_upwards [ht.eventually (hS _ hz r ((mem_rootsAt h).mp hr)), h₃ r hr] with w hw hw'
    exact hw hw'
  apply hh.congr
  filter_upwards [eventually_roots h hs g h₁ h₂ h₃, hc] with w hw hw'
  rw [part, ← hw.2, Finset.prod_image hw.1]
  exact Finset.prod_congr rfl fun r hr => by simp only [G, hw' r hr]

end UniformSkoda.Connected
