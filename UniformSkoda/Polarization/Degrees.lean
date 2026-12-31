module

public import UniformSkoda.Polarization.System
public import UniformSkoda.Polarization.Mul
public import UniformSkoda.Polarization.Generators

/-!
# Generating the same affine chart in all large degrees

A section of degree `m * p + 1` which does not vanish on the chosen
open provides the missing residues modulo `m`. Multiplying the
numerators and denominator by the same section leaves every ratio
unchanged on that open.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open UniformSkoda.ProjectiveScheme MvPolynomial

namespace UniformSkoda.Polarization.Bundle

theorem eventually_degrees {m : ℕ} (hm : 0 < m) (p K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ k r : ℕ, K ≤ k ∧ n = m * k + (m * p + 1) * r := by
  filter_upwards [eventually_ge_atTop ((p * m + K) * m)] with n hn
  have hq := (Nat.le_div_iff_mul_le hm).mpr hn
  have hpm := Nat.mul_le_mul_left p (Nat.mod_lt n hm).le
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show p * (n % m) ≤ n / m by omega)
  refine ⟨k, n % m, by omega, ?_⟩
  calc
    n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
    _ = _ := by rw [hk]; ring

namespace Section

variable {X : Scheme.{0}} {ι : Type} {L : Bundle X ι} {m n : ℕ}
    (s : L.Section m) (σ : X ⟶ ground)

/-- Finitely many ratios with denominator `s` generate the ring of
regular functions on the nonvanishing open of `s`. -/
@[expose] def Generates : Prop :=
  ∃ (b : ℕ) (t : Fin b → L.Section m),
    Function.Surjective (eval₂Hom (scalar σ s.locus) (fun j => s.ratio (t j)))

theorem ratio_mul_right (t : L.Section m) (u : L.Section n) :
    (s.mul u).ratio (t.mul u) =
      res (show (s.mul u).locus ≤ s.locus by rw [locus_mul]; exact inf_le_left) (s.ratio t) := by
  apply ((s.mul u).ratio_eq_iff (t.mul u)).mpr
  intro i
  let W := X.basicOpen ((s.mul u).val i)
  have hi : W ≤ L.U i := X.basicOpen_le _
  have hs : W ≤ s.locus := ((s.mul u).le_locus i).trans
    (by rw [locus_mul]; exact inf_le_left)
  rw [res_res]
  change res hi (s.val i * u.val i) * res hs (s.ratio t) = res hi (t.val i * u.val i)
  rw [map_mul, map_mul, mul_right_comm, s.mul_ratio t i hi hs]

theorem locus_le_pow (k : ℕ) : s.locus ≤ (s.pow k).locus := by
  cases k with
  | zero =>
    have he : (s.pow 0).locus = ⊤ := by
      simp only [locus, Section.pow, pow_zero, X.basicOpen_one, L.cover]
    exact le_top.trans_eq he.symm
  | succ k => exact (s.locus_pow (Nat.succ_pos k)).ge

variable {s σ}

theorem Generates.mul (h : s.Generates σ) (u : L.Section n) (hu : s.locus ≤ u.locus) :
    (s.mul u).Generates σ := by
  obtain ⟨b, t, ht⟩ := h
  refine ⟨b, fun j => (t j).mul u, ?_⟩
  simp_rw [fun j => s.ratio_mul_right (t j) u]
  exact surjective_res σ ((s.locus_mul u).trans (inf_eq_left.mpr hu)) ht

variable [Finite ι] [QuasiSeparatedSpace X] (σ) [LocallyOfFiniteType σ]

/-- For sufficiently large multiples all the local generators have
the desired degree. -/
theorem eventually_generates (s : L.Section m) (ha : IsAffineOpen s.locus) :
    ∀ᶠ k : ℕ in atTop, (s.pow k).Generates σ := by
  obtain ⟨b, F, hF⟩ := exists_affine_generators σ s.locus ha
  exact (s.eventually_generate σ hF).mono fun _ h => ⟨b, h⟩

/-- Use two coprime degrees on the same chart to cover every
sufficiently large degree. -/
theorem eventually_generates_on_locus (hm : 0 < m) (s : L.Section m)
    (ha : IsAffineOpen s.locus)
    {p : ℕ} (t : L.Section (m * p + 1)) (ht : s.locus ≤ t.locus) :
    ∀ᶠ n : ℕ in atTop, ∃ u : L.Section n, u.locus = s.locus ∧ u.Generates σ := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((s.eventually_generates σ ha).and (eventually_gt_atTop 0))
  filter_upwards [eventually_degrees hm p K] with n hn
  obtain ⟨k, r, hk, rfl⟩ := hn
  obtain ⟨hg, hk'⟩ := hK k hk
  have ht' : (s.pow k).locus ≤ (t.pow r).locus :=
    (s.locus_pow hk').le.trans (ht.trans (t.locus_le_pow r))
  exact ⟨(s.pow k).mul (t.pow r),
    ((s.pow k).locus_mul _).trans ((inf_eq_left.mpr ht').trans (s.locus_pow hk')),
    hg.mul _ ht'⟩

end Section
end UniformSkoda.Polarization.Bundle
