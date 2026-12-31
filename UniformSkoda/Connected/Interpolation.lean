module

public import UniformSkoda.Connected.Line
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-!
# From line restrictions to a multivariate polynomial

Successive Lagrange interpolation in coordinate directions gives a
single polynomial on a neighbourhood of one regular point. Restriction
to arbitrary lines through that point extends the identity to the whole
complement of the discriminant.
-/

public section
noncomputable section

open Set Filter Polynomial
open scoped Topology

namespace UniformSkoda.Connected

variable {ι : Type*} {D : MvPolynomial ι ℂ} {f : (ι → ℂ) → ℂ} {n : ℕ}

/-- The restriction to every complex line meeting D ≠ 0 agrees with a
polynomial of degree at most n off the zeros of D. -/
@[expose] def OnLines (D : MvPolynomial ι ℂ) (f : (ι → ℂ) → ℂ) (n : ℕ) : Prop :=
  ∀ x v, (∃ z : ℂ, MvPolynomial.eval (x + z • v) D ≠ 0) →
    ∃ p : ℂ[X], p.natDegree ≤ n ∧
      ∀ z : ℂ, MvPolynomial.eval (x + z • v) D ≠ 0 → p.eval z = f (x + z • v)

private theorem eval_substitution (p : ℂ[X]) (i : ι) (w : ι → ℂ) :
    MvPolynomial.eval w (aeval (MvPolynomial.X i) p) = p.eval (w i) := by
  rw [← MvPolynomial.aeval_eq_eval, ← aeval_algHom_apply, MvPolynomial.aeval_X]
  simp

private theorem interpolate_at (s : Finset ℂ) (p : ℂ[X]) (h : p.natDegree < s.card) (z : ℂ) :
    p.eval z = ∑ a ∈ s, p.eval a * (Lagrange.basis s id a).eval z := by
  classical
  have hd : p.degree < (s.card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr h)
  have he := Lagrange.eq_interpolate (v := id) (injOn_id _) hd
  conv_lhs => rw [he, Lagrange.interpolate_apply, eval_finsetSum]
  simp only [id_eq, eval_mul, eval_C]

private theorem OnLines.local_on [DecidableEq ι] (h : OnLines D f n) (s : Finset ι)
    (x y : ι → ℂ) (hy : MvPolynomial.eval (s.piecewise y x) D ≠ 0) :
    ∃ P : MvPolynomial ι ℂ, ∀ᶠ w in 𝓝 y, MvPolynomial.eval w P = f (s.piecewise w x) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨MvPolynomial.C (f x), by simp⟩
  | @insert i s hi ih =>
    let v : ι → ℂ := Pi.single i 1
    let B (w : ι → ℂ) := s.piecewise w (Function.update x i 0)
    have hb : Continuous B := by
      apply continuous_pi
      intro j
      by_cases hj : j ∈ s
      · simpa [B, hj] using (continuous_apply j : Continuous fun w : ι → ℂ => w j)
      · simp [B, hj, continuous_const]
    have hadd (w : ι → ℂ) (z : ℂ) :
        B w + z • v = s.piecewise w (Function.update x i z) := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [B, v, hi]
      · by_cases hj : j ∈ s <;> simp [hj, B, v, Pi.single_eq_of_ne hji, Function.update_of_ne hji]
    have hline (w : ι → ℂ) : B w + w i • v = (insert i s).piecewise w x := by
      rw [hadd]
      ext j
      by_cases hji : j = i
      · subst j
        simp [hi]
      · by_cases hj : j ∈ s <;> simp [hj, hji]
    have hn : MvPolynomial.eval (B y + y i • v) D ≠ 0 := by rwa [hline]
    have hcont : Continuous fun z : ℂ => MvPolynomial.eval (B y + z • v) D :=
      D.continuous_eval.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hgood : {z : ℂ | MvPolynomial.eval (B y + z • v) D ≠ 0} ∈ 𝓝 (y i) :=
      hcont.continuousAt.eventually_ne hn
    obtain ⟨t, ht, hk⟩ := (infinite_of_mem_nhds _ hgood).exists_subset_card_eq (n + 1)
    have hnode (a : ℂ) (ha : a ∈ t) :
        ∃ P : MvPolynomial ι ℂ, ∀ᶠ w in 𝓝 y,
          MvPolynomial.eval (B w + a • v) D ≠ 0 ∧
          MvPolynomial.eval w P = f (B w + a • v) := by
      have ha' : MvPolynomial.eval (B y + a • v) D ≠ 0 := ht ha
      obtain ⟨P, hP⟩ := ih (Function.update x i a) (by rwa [← hadd])
      have hc : Continuous fun w => MvPolynomial.eval (B w + a • v) D :=
        D.continuous_eval.comp (hb.add continuous_const)
      refine ⟨P, (hc.continuousAt.eventually_ne ha').and ?_⟩
      simpa only [hadd] using hP
    choose! P hP using hnode
    refine ⟨∑ a ∈ t, P a * aeval (MvPolynomial.X i) (Lagrange.basis t id a), ?_⟩
    have hc : Continuous fun w => MvPolynomial.eval (B w + w i • v) D :=
      D.continuous_eval.comp (hb.add ((continuous_apply i).smul continuous_const))
    filter_upwards [hc.continuousAt.eventually_ne hn, (eventually_all_finset t).mpr hP]
      with w hw hw'
    obtain ⟨p, hp, he⟩ := h (B w) v ⟨w i, hw⟩
    rw [← hline, ← he (w i) hw, interpolate_at t p (by omega), map_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [map_mul, eval_substitution, (hw' a ha).2, he _ (hw' a ha).1]

theorem exists_eval_ne {D : MvPolynomial ι ℂ} (hd : D ≠ 0) :
    ∃ y, MvPolynomial.eval y D ≠ 0 := by
  by_contra! h
  exact hd (MvPolynomial.funext fun y => by rw [h y, map_zero])

/-- Bounded degree on lines gives a single polynomial on the principal open. -/
theorem OnLines.polynomial [Fintype ι] (h : OnLines D f n) (hd : D ≠ 0) :
    ∃ P : MvPolynomial ι ℂ, ∀ x, MvPolynomial.eval x D ≠ 0 → MvPolynomial.eval x P = f x := by
  classical
  obtain ⟨y, hy⟩ := exists_eval_ne hd
  obtain ⟨P, hP⟩ := h.local_on Finset.univ y y (by simpa)
  simp only [Finset.piecewise_univ] at hP
  refine ⟨P, fun x hx => ?_⟩
  let v := x - y
  have h₀ : MvPolynomial.eval (y + (0 : ℂ) • v) D ≠ 0 := by simpa
  obtain ⟨p, _, hp⟩ := h y v ⟨0, h₀⟩
  have ht : Tendsto (fun z : ℂ => y + z • v) (𝓝 0) (𝓝 y) := by
    have hc : Continuous fun z : ℂ => y + z • v := by fun_prop
    simpa using hc.tendsto 0
  have he : linePoly y v P = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0 : ℂ)
    filter_upwards [ht.eventually hP, ht.eventually (D.continuous_eval.continuousAt.eventually_ne hy)]
      with z hz hdz
    exact (eval_linePoly y v P z).trans (hz.trans (hp z hdz).symm)
  have h1 : y + (1 : ℂ) • v = x := by simp [v]
  rw [← h1] at hx ⊢
  rw [← eval_linePoly, he, hp _ hx]

end UniformSkoda.Connected
