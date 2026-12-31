module

public import UniformSkoda.Polarization.Bundle
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Clearing denominators in powers of a line bundle

On the nonvanishing locus of a section `s` of `L^m`, a regular function
`f` gives a section `f s^k` for every `k`. For all sufficiently large
`k` this section extends to `X`. First clear denominators on the affine
trivializations. A further common power kills the differences on their
overlaps. This step works with zero divisors and only requires the
overlaps to be quasi-compact.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter

namespace UniformSkoda.Polarization.Bundle.Section

variable {X : Scheme.{0}} {ι : Type} {L : Bundle X ι} {m : ℕ}

/-- A localized function has an affine numerator at every large exponent. -/
private theorem eventually_numerator {U : X.Opens} (hU : IsAffineOpen U)
    (a : Γ(X, U)) (f : Γ(X, X.basicOpen a)) :
    ∀ᶠ k : ℕ in atTop, ∃ z : Γ(X, U),
      res (X.basicOpen_le a) z = f * res (X.basicOpen_le a) a ^ k := by
  obtain ⟨k, z, hz⟩ := (hU.isLocalization_basicOpen a).surj a f
  change f * res (X.basicOpen_le a) a ^ k = res (X.basicOpen_le a) z at hz
  filter_upwards [eventually_ge_atTop k] with l hl
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
  exact ⟨z * a ^ r, by rw [map_mul, map_pow, pow_add, ← mul_assoc, hz]⟩

/-- Equality on `D(a)` becomes equality on the overlap after multiplication
by a sufficiently high power. No cancellation of `a` is used. -/
private theorem eventually_clear {U : X.Opens} (hU : IsCompact (U : Set X))
    (a b c : Γ(X, U)) (he : res (X.basicOpen_le a) b = res (X.basicOpen_le a) c) :
    ∀ᶠ r : ℕ in atTop, a ^ r * b = a ^ r * c := by
  have hz : res (X.basicOpen_le a) (b - c) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨r, hr⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact
    X hU (b - c) a hz
  rw [mul_sub, sub_eq_zero] at hr
  filter_upwards [eventually_ge_atTop r] with k hk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, pow_add, mul_assoc, mul_assoc, hr]

section Overlap

variable (s : L.Section m) (f : Γ(X, s.locus)) {k : ℕ}
    (a : ∀ i, Γ(X, L.U i))
    (ha : ∀ i, res (X.basicOpen_le (s.val i)) (a i) =
      res (s.le_locus i) f * res (X.basicOpen_le (s.val i)) (s.val i) ^ k)

include ha in
private theorem numerator_res (i : ι) (W : X.Opens) (hi : W ≤ L.U i) (hw : W ≤ s.locus) :
    res hi (a i) = res hw f * res hi (s.val i) ^ k := by
  have h : W ≤ X.basicOpen (s.val i) := (le_inf hi hw).trans (s.inf_locus i).le
  simpa only [map_mul, map_pow, res_res] using congrArg (res h) (ha i)

include ha in
private theorem numerator_agree_locus (i j : ι) (W : X.Opens)
    (hi : W ≤ L.U i) (hj : W ≤ L.U j) (hw : W ≤ s.locus) :
    res hi (a i) = res (le_inf hi hj) (L.g i j).val ^ (m * k) * res hj (a j) := by
  rw [s.numerator_res f a ha i W hi hw, s.numerator_res f a ha j W hj hw,
    s.agree i j W hi hj, mul_pow, pow_mul]
  ac_rfl

include ha in
private theorem eventually_agree [QuasiSeparatedSpace X] (i j : ι) :
    ∀ᶠ r : ℕ in atTop, ∀ (W : X.Opens) (hi : W ≤ L.U i) (hj : W ≤ L.U j),
      res hi (s.val i ^ r * a i) =
        res (le_inf hi hj) (L.g i j).val ^ (m * (k + r)) * res hj (s.val j ^ r * a j) := by
  let U := L.U i ⊓ L.U j
  have hU : IsCompact (U : Set X) :=
    (L.affine i).isCompact.inter_of_isOpen (L.affine j).isCompact (L.U i).isOpen (L.U j).isOpen
  have hi : U ≤ L.U i := inf_le_left
  have hj : U ≤ L.U j := inf_le_right
  let x := res hi (s.val i)
  have hx : X.basicOpen x ≤ s.locus := by
    rw [show X.basicOpen x = U ⊓ X.basicOpen (s.val i) from basicOpen_res hi _]
    exact inf_le_right.trans (s.le_locus i)
  have he : res (X.basicOpen_le x) (res hi (a i)) = res (X.basicOpen_le x)
      (res (le_inf hi hj) (L.g i j).val ^ (m * k) * res hj (a j)) := by
    simp only [map_mul, map_pow, res_res]
    exact s.numerator_agree_locus f a ha i j _ ((X.basicOpen_le x).trans hi)
      ((X.basicOpen_le x).trans hj) hx
  filter_upwards [eventually_clear hU x _ _ he] with r hr
  intro W hi' hj'
  have hw := congrArg (res (le_inf hi' hj')) hr
  simp only [x, map_mul, map_pow, res_res] at hw ⊢
  rw [hw, s.agree i j W hi' hj', mul_pow, ← pow_mul, Nat.mul_add, pow_add]
  ring

end Overlap

variable [Finite ι] [QuasiSeparatedSpace X] (s : L.Section m) (f : Γ(X, s.locus))

/-- Every sufficiently high power of the section clears the denominators
of the given function, simultaneously on all trivializations and overlaps. -/
theorem eventually_extension :
    ∀ᶠ k : ℕ in atTop, ∃ t : L.Section (m * k), ∀ i,
      res (X.basicOpen_le (s.val i)) (t.val i) =
        res (s.le_locus i) f * res (X.basicOpen_le (s.val i)) (s.val i) ^ k := by
  obtain ⟨k, hk⟩ := (eventually_all.mpr fun i =>
    eventually_numerator (L.affine i) (s.val i) (res (s.le_locus i) f)).exists
  choose a ha using hk
  obtain ⟨r, hr⟩ := eventually_atTop.mp (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => s.eventually_agree f a ha i j)
  filter_upwards [eventually_ge_atTop (k + r)] with n hn
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_assoc]
  refine ⟨⟨fun i => s.val i ^ (r + l) * a i, hr _ (Nat.le_add_right r l)⟩, ?_⟩
  intro i
  dsimp only
  rw [map_mul, map_pow, ha i, pow_add _ k (r + l)]
  ac_rfl

/-- One positive exponent suffices for a single function. -/
theorem exists_extension :
    ∃ k : ℕ, 0 < k ∧ ∃ t : L.Section (m * k), ∀ i,
      res (X.basicOpen_le (s.val i)) (t.val i) =
        res (s.le_locus i) f * res (X.basicOpen_le (s.val i)) (s.val i) ^ k :=
  ((eventually_gt_atTop 0).and (s.eventually_extension f)).exists

/-- A finite family of regular functions, for example generators of the
coordinate algebra on the nonvanishing locus, has a common exponent. -/
theorem eventually_extensions {κ : Type*} [Finite κ] (F : κ → Γ(X, s.locus)) :
    ∀ᶠ k : ℕ in atTop, ∃ t : κ → L.Section (m * k), ∀ j i,
      res (X.basicOpen_le (s.val i)) ((t j).val i) =
        res (s.le_locus i) (F j) * res (X.basicOpen_le (s.val i)) (s.val i) ^ k := by
  filter_upwards [eventually_all.mpr fun j => s.eventually_extension (F j)] with k hk
  exact Classical.axiomOfChoice hk

end UniformSkoda.Polarization.Bundle.Section
