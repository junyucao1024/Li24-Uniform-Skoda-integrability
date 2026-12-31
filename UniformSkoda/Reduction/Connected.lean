module

public import UniformSkoda.Reduction.AlgebraicFamily
public import UniformSkoda.Reduction.ProjectiveModel

/-!
# Identification of the original projective fibres

At a nonzero parameter the complex points of the given homogeneous
equations are homeomorphic to the fibre used in the analytic argument.
In particular the connectedness hypothesis passes to every such fibre.
-/

public section
noncomputable section

open Set Filter
open scoped Topology

namespace UniformSkoda.Reduction.Projective.AlgebraicFamily

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k : ℕ}
    (F : AlgebraicFamily s d k) (A : CurveChart s) (m : ℕ) (hm : 0 < m)

/-- The complex projective zero set over the algebraic base point `q`. -/
@[expose] def fibre (q : ComplexPoint (Localization.Away s)) : Set (Point d) :=
  {P | ∀ j, ComplexPoint.polynomialPoint q P.rep (F.polynomial j) = 0}

variable {t : ℂ} (ht : t ∈ A.U) (hn : t ≠ 0)

include hn in
theorem mem_fibre_iff (P : Point d) :
    P ∈ F.fibre (A.away t) ↔
      (⟨(t, P), ht⟩ : bundle A.U d) ∈ (F.equations A).zeroLocus := by
  apply forall_congr'
  intro j
  change _ ↔ (F.equations A).polynomial j (t, P.rep) = 0
  rw [F.equation A t ht hn, mul_eq_zero, or_iff_right (pow_ne_zero _ hn)]

/-- Identification preserving the given projective embedding. -/
def fibreHomeomorph (ht : t ∈ A.U) (hn : t ≠ 0) :
    F.fibre (A.away t) ≃ₜ ((F.equations A).fsFamily m hm).fibre t where
  toFun P := ⟨⟨⟨(t, P.val), ht⟩, (F.mem_fibre_iff A ht hn P.val).mp P.property⟩, rfl⟩
  invFun x := ⟨point x.val.val, by
    apply (F.mem_fibre_iff A ht hn _).mpr
    have hx : parameter x.val.val = t := x.property
    have he : (⟨(t, point x.val.val), ht⟩ : bundle A.U d) = x.val.val :=
      Subtype.ext (Prod.ext hx.symm rfl)
    rw [he]
    exact x.val.property⟩
  left_inv _ := rfl
  right_inv x := by
    have hx : parameter x.val.val = t := x.property
    exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext hx.symm rfl)))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_const.prodMk continuous_subtypeVal
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_point A.U d).comp (continuous_subtypeVal.comp continuous_subtypeVal)

include ht hn in
theorem isConnected_fibre (h : IsConnected (F.fibre (A.away t))) :
    IsConnected (((F.equations A).fsFamily m hm).fibre t) := by
  have hc := isConnected_iff_connectedSpace.mp h
  exact isConnected_iff_connectedSpace.mpr
    ((F.fibreHomeomorph A m hm ht hn).connectedSpace_iff.mp hc)

theorem eventually_isConnected_fibre
    (h : ∀ q : ComplexPoint (Localization.Away s), IsConnected
      {P : Point d | ∀ j, ComplexPoint.polynomialPoint q P.rep (F.polynomial j) = 0}) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsConnected (((F.equations A).fsFamily m hm).fibre t) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (A.U.isOpen.mem_nhds A.zero),
    self_mem_nhdsWithin] with t ht hn
  exact F.isConnected_fibre A m hm ht hn (h _)

end UniformSkoda.Reduction.Projective.AlgebraicFamily
