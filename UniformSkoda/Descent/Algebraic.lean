module

public import UniformSkoda.Descent.Projective
public import UniformSkoda.Fibre
public import UniformSkoda.Reduction.AlgebraicModel

/-!
# Uniform integrability by integration by parts over the algebraic base
-/

public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace UniformSkoda.Descent

open Reduction Reduction.Projective KaehlerDifferential

/-- The analytic estimate of §3.2 for the algebraic family. Only the
original smoothness, dimension and connectedness hypotheses enter.
The proof constructs the reduced model on which §2 applies. -/
theorem algebraic {R : Type*} [CommRing R] [Algebra ℂ R]
    {s : R} (A : CurveChart s) {d k n : ℕ}
    (F : AlgebraicFamily s d k) (m : ℕ) (hm : 0 < m)
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (F.fibre q)) (η : F.Trivialization (n + 1)) :
    (η.analyticForm A).Estimate ((F.equations A).fsFamily m hm) := by
  have hd := F.add_one_le_ambient A hs hr hc
  have hsub := F.submersive_of_smooth (Nat.add_sub_of_le hd) hs hr
  exact projective (F.equations A) hm (η.analyticForm A) A.zero
    (Nat.sub_sub_self hd) (F.jacobianCondition A hsub)
    (F.eventually_isConnected_fibre A m hm hc)

end UniformSkoda.Descent
