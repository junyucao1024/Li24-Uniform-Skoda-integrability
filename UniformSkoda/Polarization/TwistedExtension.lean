module

public import UniformSkoda.Polarization.Mul
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Extending a frame over the nonvanishing locus

Suppose `D(s)` lies in one trivializing open of `L`. For each fixed
degree `q`, extend the corresponding frame of `L^q` after multiplying
by high powers of `s`. Multiplying once more by `s` gives exactly the
prescribed nonvanishing locus. This applies to every residue class of
the tensor degree and does not require a reduced scheme.
-/

public section
noncomputable section

open AlgebraicGeometry Filter

namespace UniformSkoda.Polarization.Bundle.Section

variable {X : Scheme.{0}} {ι : Type} {L : Bundle X ι} {m : ℕ}
    (s : L.Section m) (i : ι) (h : s.locus ≤ L.U i) (q : ℕ)

/-- On the `j`th chart the chosen frame is the unit `g_{ji}^q`. -/
private theorem eventually_frame_numerator (j : ι) :
    ∀ᶠ k : ℕ in atTop, ∃ z : Γ(X, L.U j),
      res (X.basicOpen_le (s.val j)) z =
        res (le_inf (X.basicOpen_le (s.val j)) ((s.le_locus j).trans h)) (L.g j i).val ^ q *
        res (X.basicOpen_le (s.val j)) (s.val j) ^ k := by
  let f := res (le_inf (X.basicOpen_le (s.val j)) ((s.le_locus j).trans h)) (L.g j i).val ^ q
  obtain ⟨k, z, hz⟩ := ((L.affine j).isLocalization_basicOpen (s.val j)).surj _ f
  change f * res (X.basicOpen_le (s.val j)) (s.val j) ^ k =
    res (X.basicOpen_le (s.val j)) z at hz
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨z * s.val j ^ r, by rw [map_mul, map_pow, pow_add, ← mul_assoc, hz]⟩

section Overlap

variable {k : ℕ} (a : ∀ j, Γ(X, L.U j))
    (ha : ∀ j, res (X.basicOpen_le (s.val j)) (a j) =
      res (le_inf (X.basicOpen_le (s.val j)) ((s.le_locus j).trans h)) (L.g j i).val ^ q *
      res (X.basicOpen_le (s.val j)) (s.val j) ^ k)

include ha in
private theorem frame_numerator_res (j : ι) (W : X.Opens)
    (hj : W ≤ L.U j) (hw : W ≤ s.locus) :
    res hj (a j) = res (le_inf hj (hw.trans h)) (L.g j i).val ^ q * res hj (s.val j) ^ k := by
  have hW : W ≤ X.basicOpen (s.val j) := (le_inf hj hw).trans (s.inf_locus j).le
  simpa only [map_mul, map_pow, res_res] using congrArg (res hW) (ha j)

include ha in
private theorem frame_agree_locus (j l : ι) (W : X.Opens)
    (hj : W ≤ L.U j) (hl : W ≤ L.U l) (hw : W ≤ s.locus) :
    res hj (a j) = res (le_inf hj hl) (L.g j l).val ^ (m * k + q) * res hl (a l) := by
  rw [s.frame_numerator_res i h q a ha j W hj hw, s.frame_numerator_res i h q a ha l W hl hw,
    s.agree j l W hj hl, ← L.change j l i W hj hl (hw.trans h),
    mul_pow, mul_pow, ← pow_mul, pow_add]
  ring

include ha in
private theorem eventually_frame_agree [QuasiSeparatedSpace X] (j l : ι) :
    ∀ᶠ r : ℕ in atTop, ∀ (W : X.Opens) (hj : W ≤ L.U j) (hl : W ≤ L.U l),
      res hj (s.val j ^ r * a j) =
        res (le_inf hj hl) (L.g j l).val ^ (m * (k + r) + q) * res hl (s.val l ^ r * a l) := by
  let U := L.U j ⊓ L.U l
  have hU : IsCompact (U : Set X) :=
    (L.affine j).isCompact.inter_of_isOpen (L.affine l).isCompact (L.U j).isOpen (L.U l).isOpen
  have hj : U ≤ L.U j := inf_le_left
  have hl : U ≤ L.U l := inf_le_right
  let x := res hj (s.val j)
  have hx : X.basicOpen x ≤ s.locus := by
    rw [show X.basicOpen x = U ⊓ X.basicOpen (s.val j) from basicOpen_res hj _]
    exact inf_le_right.trans (s.le_locus j)
  let b := res hj (a j)
  let c := res (le_inf hj hl) (L.g j l).val ^ (m * k + q) * res hl (a l)
  have he : res (X.basicOpen_le x) b = res (X.basicOpen_le x) c := by
    simp only [b, c, map_mul, map_pow, res_res]
    exact s.frame_agree_locus i h q a ha j l _ ((X.basicOpen_le x).trans hj)
      ((X.basicOpen_le x).trans hl) hx
  obtain ⟨r, hr⟩ := (isLocalization_basicOpen_of_qcqs (U := U)
    hU (.of_quasiSeparatedSpace _) x).exists_of_eq x (a := b) (b := c) he
  filter_upwards [eventually_ge_atTop r] with n hn
  have hn' : x ^ n * b = x ^ n * c := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm, pow_add, mul_assoc, mul_assoc, hr]
  intro W hj' hl'
  have hw := congrArg (res (le_inf hj' hl')) hn'
  simp only [x, b, c, map_mul, map_pow, res_res] at hw ⊢
  rw [hw, s.agree j l W hj' hl', mul_pow, ← pow_mul, Nat.mul_add,
    pow_add _ (m * k) q, pow_add _ (m * k + m * n) q, pow_add _ (m * k) (m * n)]
  ring

end Overlap

variable [Finite ι] [QuasiSeparatedSpace X]

include h in
/-- For arbitrary fixed `q`, the prescribed locus occurs in every
sufficiently high degree of the form `m * k + q`. -/
theorem eventually_twist_degree :
    ∀ᶠ k : ℕ in atTop, ∃ t : L.Section (m * k + q), t.locus = s.locus := by
  obtain ⟨k, hk⟩ := (eventually_all.mpr fun j => s.eventually_frame_numerator i h q j).exists
  choose a ha using hk
  obtain ⟨r, hr⟩ := eventually_atTop.mp (eventually_all.mpr fun j =>
    eventually_all.mpr fun l => s.eventually_frame_agree i h q a ha j l)
  filter_upwards [eventually_ge_atTop (k + r + 1)] with n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  let t : L.Section (m * (k + (r + d)) + q) :=
    ⟨fun j => s.val j ^ (r + d) * a j, hr _ (Nat.le_add_right r d)⟩
  have ht : s.locus ≤ t.locus := by
    apply iSup_le
    intro j
    have hu : IsUnit (res (X.basicOpen_le (s.val j)) (t.val j)) := by
      dsimp only [t]
      rw [map_mul, map_pow, ha j]
      have hs := isUnit_res (X.basicOpen_le (s.val j)) (le_refl _)
      exact (hs.pow _).mul ((((L.g j i).isUnit.map _).pow _).mul (hs.pow _))
    have he := X.basicOpen_of_isUnit hu
    rw [basicOpen_res] at he
    exact he.symm.le.trans (inf_le_right.trans (t.le_locus j))
  have he : m * (k + (r + d)) + q + m = m * (k + r + 1 + d) + q := by ring
  exact ⟨(t.mul s).cast he, by rw [locus_cast, locus_mul, inf_eq_right.mpr ht]⟩

include h in
/-- Consecutive tensor degrees on a single affine piece. -/
theorem eventually_twist :
    ∀ᶠ k : ℕ in atTop, ∃ t : L.Section (m * k + 1), t.locus = s.locus :=
  s.eventually_twist_degree i h 1

include h in
theorem exists_twist :
    ∃ k : ℕ, 0 < k ∧ ∃ t : L.Section (m * k + 1), t.locus = s.locus :=
  ((eventually_gt_atTop 0).and (s.eventually_twist i h)).exists

end UniformSkoda.Polarization.Bundle.Section
