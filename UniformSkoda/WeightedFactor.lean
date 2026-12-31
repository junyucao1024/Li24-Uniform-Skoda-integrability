module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Local factorization on the complement of a simple normal crossings divisor

Li, §3.1. In a ring in which the equation of the central fibre is a unit
times a product of primes, every unit on its principal open complement
becomes a unit times a monomial after clearing a power of the equation.
The proof extracts primes one at a time. It uses only the primality of
the given equations and cancellation.
-/

public section

namespace UniformSkoda

variable {R S I : Type*} [CommRing R] [IsDomain R]

/-- Split the power of a prime between two factors of a product. -/
theorem split_dvd_prime_pow_mul {x : R} (hx : Prime x) (N : ℕ)
    {g y : R} (hg : g ∣ x ^ N * y) :
    ∃ k ≤ N, ∃ c : R, c ∣ y ∧ g = x ^ k * c := by
  induction N generalizing g with
  | zero => exact ⟨0, le_rfl, g, by simpa using hg, by simp⟩
  | succ N ih =>
    obtain ⟨h, he⟩ := hg
    rw [pow_succ', mul_assoc] at he
    have hd : x ∣ g * h := ⟨_, he.symm⟩
    rcases hx.dvd_or_dvd hd with ⟨g', rfl⟩ | ⟨h', rfl⟩
    · rw [mul_assoc x g'] at he
      obtain ⟨k, hk, c, hc, hgc⟩ := ih (g := g') ⟨h, mul_left_cancel₀ hx.ne_zero he⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, c, hc, by rw [hgc, pow_succ', mul_assoc]⟩
    · rw [mul_left_comm g x] at he
      obtain ⟨k, hk, c, hc, hgc⟩ := ih (g := g) ⟨h', mul_left_cancel₀ hx.ne_zero he⟩
      exact ⟨k, hk.trans (Nat.le_succ _), c, hc, hgc⟩

/-- Every divisor of a product of prescribed prime powers is a monomial
in the same primes, up to a unit. This also allows repeated primes. -/
theorem factor_dvd_prime_powers (s : Finset I) {x : I → R} (hx : ∀ i, Prime (x i))
    (N : I → ℕ) {g : R} (hg : g ∣ ∏ i ∈ s, x i ^ N i) :
    ∃ (u : Rˣ) (k : I → ℕ), (∀ i, k i ≤ N i) ∧ g = ↑u * ∏ i ∈ s, x i ^ k i := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty =>
    rw [Finset.prod_empty] at hg
    have hu := isUnit_of_dvd_one hg
    exact ⟨hu.unit, fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hg
    obtain ⟨k, hk, c, hc, hgc⟩ := split_dvd_prime_pow_mul (hx i) (N i) hg
    obtain ⟨u, m, hm, hcm⟩ := ih hc
    refine ⟨u, Function.update m i k, ?_, ?_⟩
    · intro j
      by_cases h : j = i
      · simpa [h] using hk
      · simpa [h] using hm j
    · have hprod : (∏ j ∈ s, x j ^ Function.update m i k j) = ∏ j ∈ s, x j ^ m j := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
      rw [Finset.prod_insert hi, Function.update_self, hprod, hgc, hcm, mul_left_comm]

variable [Fintype I] [CommRing S] [Algebra R S]

/-- An invertible function on the principal open `D(t)`, where `t` cuts
out a reduced crossing, has a monomial numerator after clearing poles. -/
theorem factor_unit_away {t : R} [IsLocalization.Away t S]
    {x : I → R} (hx : ∀ i, Prime (x i)) {a : R} (ha : IsUnit a)
    (ht : t = a * ∏ i, x i) {v : S} (hv : IsUnit v) :
    ∃ (N : ℕ) (u : Rˣ) (k : I → ℕ),
      v * algebraMap R S t ^ N = algebraMap R S (↑u * ∏ i, x i ^ k i) := by
  obtain ⟨N, g, hg⟩ := IsLocalization.Away.surj t v
  have hunit : IsUnit (algebraMap R S g) :=
    hg ▸ hv.mul (IsLocalization.Away.algebraMap_pow_isUnit t N)
  obtain ⟨m, hm⟩ := (IsLocalization.Away.algebraMap_isUnit_iff t).mp hunit
  rw [ht, mul_pow, (ha.pow _).dvd_mul_left, ← Finset.prod_pow] at hm
  obtain ⟨u, k, _, he⟩ := factor_dvd_prime_powers Finset.univ hx (fun _ => m) hm
  exact ⟨N, u, k, he ▸ hg⟩

end UniformSkoda
