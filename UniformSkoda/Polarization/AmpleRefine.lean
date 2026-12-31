module

public import UniformSkoda.Polarization.AmpleCover
public import UniformSkoda.Polarization.Mul
public import UniformSkoda.Polarization.Extension

/-!
# Affine nonvanishing loci subordinate to a prescribed open cover

On the affine locus of a section `s`, take a principal open contained
in the desired chart. Clear denominators to extend `f s^k` to a global
section `t`. Multiplication by `s` removes any residual nonvanishing
locus outside the original open. The resulting sections can be raised
to a common degree without changing their loci.
-/

public section
noncomputable section

open AlgebraicGeometry TopologicalSpace

namespace UniformSkoda.Polarization.Bundle

variable {X : Scheme.{0}} {ι : Type} {L : Bundle X ι}

namespace Section

variable {m k : ℕ}

/-- An extension of `f s^k` can be multiplied by `s` to give precisely
the prescribed principal open as nonvanishing locus. -/
theorem locus_mul_extension (s : L.Section m) (f : Γ(X, s.locus))
    (t : L.Section (m * k)) (ht : ∀ i,
      res (X.basicOpen_le (s.val i)) (t.val i) =
        res (s.le_locus i) f * res (X.basicOpen_le (s.val i)) (s.val i) ^ k) :
    (s.mul t).locus = X.basicOpen f := by
  rw [s.locus_mul t]
  calc
    s.locus ⊓ t.locus = ⨆ i, X.basicOpen (s.val i) ⊓ t.locus := by
      rw [← iSup_inf_eq]
      rfl
    _ = ⨆ i, X.basicOpen (s.val i) ⊓ X.basicOpen f := by
      apply iSup_congr
      intro i
      have hu := (isUnit_res (X.basicOpen_le (s.val i)) le_rfl).pow k
      have he := congrArg X.basicOpen (ht i)
      rw [basicOpen_res, ← t.inf_locus i, ← inf_assoc, inf_eq_left.mpr (X.basicOpen_le _),
        X.basicOpen_mul, X.basicOpen_of_isUnit hu, basicOpen_res,
        inf_eq_left.mpr inf_le_left] at he
      exact he
    _ = X.basicOpen f := by
      rw [← iSup_inf_eq]
      exact inf_eq_right.mpr (X.basicOpen_le f)

end Section

namespace Ample

variable [Finite ι] [QuasiSeparatedSpace X]

/-- Affine nonvanishing loci of sections form a basis of opens. -/
theorem exists_affine_locus_le (h : L.Ample) {V : X.Opens} {x : X} (hx : x ∈ V) :
    ∃ (m : ℕ) (_ : 0 < m) (s : L.Section m),
      x ∈ s.locus ∧ IsAffineOpen s.locus ∧ s.locus ≤ V := by
  obtain ⟨m, hm, s, hs, ha⟩ := h.2 x
  obtain ⟨f, hf, hxf⟩ := ha.exists_basicOpen_le (V := V) ⟨x, hx⟩ hs
  obtain ⟨k, -, t, ht⟩ := s.exists_extension f
  refine ⟨m + m * k, by positivity, s.mul t, ?_⟩
  rw [s.locus_mul_extension f t ht]
  exact ⟨hxf, ha.basicOpen f, hf⟩

/-- Refine any given open cover by finitely many affine nonvanishing
loci of sections of one positive power. No finiteness of the given
cover or nonemptiness of the scheme is needed. -/
theorem exists_refining_cover (h : L.Ample) {κ : Type*} (V : κ → X.Opens)
    (hV : (⨆ j, V j) = ⊤) :
    ∃ (m : ℕ) (_ : 0 < m) (d : ℕ) (s : Fin d → L.Section m),
      (⨆ i, (s i).locus) = ⊤ ∧ (∀ i, IsAffineOpen (s i).locus) ∧
        ∀ i, ∃ j, (s i).locus ≤ V j := by
  let : CompactSpace X := h.1
  let P := fun U : X.Opens => IsAffineOpen U ∧ ∃ j, U ≤ V j
  have hp (x : X) : ∃ (m : ℕ) (_ : 0 < m) (s : L.Section m), x ∈ s.locus ∧ P s.locus := by
    have hx : x ∈ ⨆ j, V j := by rw [hV]; trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    obtain ⟨m, hm, s, hs, ha, hle⟩ := h.exists_affine_locus_le hj
    exact ⟨m, hm, s, hs, ha, j, hle⟩
  obtain ⟨m, hm, d, s, hs, ha⟩ := L.exists_cover_of_pointwise P hp
  exact ⟨m, hm, d, s, hs, fun i => (ha i).1, fun i => (ha i).2⟩

/-- Choose the denominators so that on each affine nonvanishing
locus the original line bundle is already trivialized. -/
theorem exists_trivial_cover (h : L.Ample) :
    ∃ (m : ℕ) (_ : 0 < m) (d : ℕ) (s : Fin d → L.Section m),
      (⨆ i, (s i).locus) = ⊤ ∧ (∀ i, IsAffineOpen (s i).locus) ∧
        ∀ i, ∃ j, (s i).locus ≤ L.U j :=
  h.exists_refining_cover L.U L.cover

end Ample
end UniformSkoda.Polarization.Bundle
