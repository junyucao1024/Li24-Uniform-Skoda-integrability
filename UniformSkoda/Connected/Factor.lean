module

public import UniformSkoda.Connected.RootPart
import Mathlib.Tactic

/-!
# Irreducible hypersurfaces over the simple-root locus

A clopen selection of roots and its complement produce polynomial
factors. A point in each set forces both factors to be nonunits.
This proves connectedness over any nonempty principal open on which
the specialized polynomials have simple roots.
-/

public section
noncomputable section

open Set Polynomial

namespace UniformSkoda.Connected

variable {ι : Type} {P : Polynomial (MvPolynomial ι ℂ)} {D : MvPolynomial ι ℂ}
    {S : Set ((ι → ℂ) × ℂ)}

theorem part_zero (h : P.Monic) {x : ι → ℂ} {r : ℂ} (hr : (specialize P x).IsRoot r)
    (hm : (x, r) ∈ S) : part P S x r = 0 := by
  classical
  exact Finset.prod_eq_zero ((mem_rootsAt h).mpr hr) (by simp [hm])

theorem part_mul_compl (h : P.Monic) {x : ι → ℂ} (hs : (specialize P x).Separable)
    (w : ℂ) : part P S x w * part P Sᶜ x w = (specialize P x).eval w := by
  classical
  rw [part, part, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ r ∈ rootsAt P x, (w - r) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hm : (x, r) ∈ S <;> simp [hm]
    _ = _ := by
      rw [Finset.prod_eq_multiset_prod, rootsAt, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr (nodup_roots hs),
        (IsAlgClosed.splits _).eval_eq_prod_roots, (monic_specialize h x).leadingCoeff, one_mul]

/-- Equality over an arbitrary principal open can be tested by evaluating
the coefficients after multiplication by its defining equation. -/
theorem eq_of_specialize_eq {Q : Polynomial (MvPolynomial ι ℂ)} (hd : D ≠ 0)
    (he : ∀ x, MvPolynomial.eval x D ≠ 0 → specialize P x = specialize Q x) : P = Q := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i

  apply mul_left_cancel₀ hd
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_mul]
  by_cases hx : MvPolynomial.eval x D = 0
  · rw [hx, zero_mul, zero_mul]
  rw [← coeff_specialize, ← coeff_specialize, he x hx]

private theorem rename_ne (hd : D ≠ 0) : MvPolynomial.rename some D ≠ 0 :=
  fun hz => hd <| MvPolynomial.rename_injective some (Option.some_injective _)
    (hz.trans (map_zero _).symm)

variable [Fintype ι]

/-- A clopen selection gives a polynomial jointly in the base and last coordinate. -/
theorem Selection.polynomial (hS : Selection P D S) (hp : P.Monic) (hd : D ≠ 0)
    (hs : ∀ x, MvPolynomial.eval x D ≠ 0 → (specialize P x).Separable) :
    ∃ Q : Polynomial (MvPolynomial ι ℂ), ∀ x, MvPolynomial.eval x D ≠ 0 →
      ∀ w, (specialize Q x).eval w = part P S x w := by
  let f (y : Option ι → ℂ) := part P S (y ∘ some) (y none)
  obtain ⟨n, hn⟩ := growth_part hp S
  have hlines : OnLines (MvPolynomial.rename some D) f n := by
    intro y v hy
    let x := y ∘ some
    let u := v ∘ some
    have he (z : ℂ) : MvPolynomial.eval (y + z • v) (MvPolynomial.rename some D) =
        (linePoly x u D).eval z := by
      rw [eval_linePoly, MvPolynomial.eval_rename]
      rfl
    have hne : linePoly x u D ≠ 0 := by
      obtain ⟨z, hz⟩ := hy
      exact fun h => hz (by rw [he, h, eval_zero])
    have hg : Growth n fun z : ℂ => f (y + z • v) :=
      hn x u (y none) (v none)
    have ha (z : ℂ) (hz : (linePoly x u D).eval z ≠ 0) :
        DifferentiableAt ℂ (fun z : ℂ => f (y + z • v)) z := by
      rw [eval_linePoly] at hz
      exact (hS.analytic_part hp hz (hs _ hz) (y none) (v none)).differentiableAt
    obtain ⟨p, hpn, hpe⟩ := hg.polynomial hne ha
    exact ⟨p, hpn, fun z hz => hpe z (by rwa [← he])⟩
  obtain ⟨F, hF⟩ := hlines.polynomial (rename_ne hd)
  refine ⟨MvPolynomial.optionEquivLeft ℂ ι F, fun x hx w => ?_⟩
  rw [specialize, ← MvPolynomial.optionEquivLeft_elim_eval]
  exact hF _ (by rw [MvPolynomial.eval_rename]; exact hx)

omit [Fintype ι] in
private theorem factor_nonunit {Q : Polynomial (MvPolynomial ι ℂ)}
    (he : ∀ x, MvPolynomial.eval x D ≠ 0 → ∀ w, (specialize Q x).eval w = part P S x w)
    (hp : P.Monic) {x : ι → ℂ} {r : ℂ} (hx : MvPolynomial.eval x D ≠ 0)
    (hr : (specialize P x).IsRoot r) (hm : (x, r) ∈ S) : ¬ IsUnit Q := by
  intro hq
  have hu : IsUnit (specialize Q x) := IsUnit.map (Polynomial.mapRingHom (MvPolynomial.eval x)) hq
  have hn := (hu.map (evalRingHom r)).ne_zero
  exact hn ((he _ hx _).trans (part_zero hp hr hm))

/-- There is no nontrivial separation of an irreducible hypersurface
over the indicated principal open. -/
theorem Selection.all_of_mem (hS : Selection P D S) (hp : P.Monic) (hi : Irreducible P)
    (hd : D ≠ 0) (hs : ∀ x, MvPolynomial.eval x D ≠ 0 → (specialize P x).Separable)
    {x y : ι → ℂ} {r s : ℂ} (hx : MvPolynomial.eval x D ≠ 0)
    (hy : MvPolynomial.eval y D ≠ 0) (hr : (specialize P x).IsRoot r)
    (ht : (specialize P y).IsRoot s) (hm : (x, r) ∈ S) : (y, s) ∈ S := by
  by_contra hn
  obtain ⟨Q, hQ⟩ := hS.polynomial hp hd hs
  obtain ⟨R, hR⟩ := hS.compl.polynomial hp hd hs
  have he : P = Q * R := by
    refine eq_of_specialize_eq hd fun z hz => Polynomial.funext fun w => ?_
    have hmul : specialize (Q * R) z = specialize Q z * specialize R z :=
      Polynomial.map_mul _
    rw [hmul, eval_mul, hQ _ hz, hR _ hz, part_mul_compl hp (hs _ hz)]
  exact (hi.isUnit_or_isUnit he).elim (factor_nonunit hQ hp hx hr hm)
    (factor_nonunit hR hp hy ht hn)

end UniformSkoda.Connected
