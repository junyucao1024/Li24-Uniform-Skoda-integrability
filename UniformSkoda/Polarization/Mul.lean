module

public import UniformSkoda.Polarization.Bundle

/-!
# Nonvanishing of a tensor product of sections

The product generates its tensor power precisely where both factors
generate theirs. This identity holds for arbitrary schemes and powers.
-/

public section
noncomputable section

open AlgebraicGeometry

namespace UniformSkoda.Polarization.Bundle.Section

variable {X : Scheme.{0}} {ι : Type} {L : Bundle X ι} {m n : ℕ}

/-- Nonvanishing loci turn tensor products into intersections. -/
theorem locus_mul (s : L.Section m) (t : L.Section n) :
    (s.mul t).locus = s.locus ⊓ t.locus := by
  change (⨆ i, X.basicOpen (s.val i * t.val i)) =
    (⨆ i, X.basicOpen (s.val i)) ⊓ t.locus
  rw [iSup_inf_eq]
  apply iSup_congr
  intro i
  rw [X.basicOpen_mul, ← t.inf_locus i, ← inf_assoc, inf_eq_left.mpr (X.basicOpen_le _)]

end UniformSkoda.Polarization.Bundle.Section
