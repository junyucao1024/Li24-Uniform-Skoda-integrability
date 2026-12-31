module

public import UniformSkoda.Reduction.AlgebraicModel
public import UniformSkoda.Reduction.Uniformization

/-!
# A reduced product atlas for a smooth projective family

In Li §3.2 a finite base change is made once for the whole family. Given
the original homogeneous equations, we construct a proper modification
and a uniformization with a single power map on the base. On each
nonzero fibre over the coordinate neighbourhood the map to the original
family is a homeomorphism preserving the projective coordinates.

The charts satisfy the reduced product equation. They are open
parametrizations and may have finite stabilizers on the central fibre.
-/

public section
noncomputable section

open Set Filter Metric TopologicalSpace KaehlerDifferential
open scoped Topology Manifold ContDiff

namespace UniformSkoda.Reduction

open Projective

variable {U : Opens ℂ} {d k n : ℕ}

namespace Modification.Uniformization

variable {S : Set (bundle U d)} {B : Modification (bundle U d) S parameter n}
    (L : B.Uniformization)

/-- Properness over every compact subset of the entire base chart after
the power base change. -/
theorem isCompact_preimage_power {K : Set ℂ} (hK : IsCompact K)
    (hU : MapsTo (fun τ : ℂ => τ ^ L.R.N) K U) :
    IsCompact (L.model.π ⁻¹' K) := by
  have hpow : IsCompact ((fun τ : ℂ => τ ^ L.R.N) '' K) :=
    hK.image (continuous_id.pow _)
  have hB : IsCompact (B.π ⁻¹' ((fun τ : ℂ => τ ^ L.R.N) '' K)) :=
    B.proper.isCompact_preimage (isCompact_preimage_parameter d hpow hU.image_subset)
  have h := Branches.isCompact_preimage L.R.covers (hB.prod hK)
  rw [L.base_eq]
  apply h.of_isClosed_subset (hK.isClosed.preimage L.R.continuous_base)
  intro x hx
  exact ⟨⟨L.R.base x, hx,
    (L.R.equation (B.continuous_π (contMDiff_parameter U d).continuous) x).symm⟩, hx⟩

theorem isCompact_fibre_power {τ : ℂ} (hU : τ ^ L.R.N ∈ U) :
    IsCompact (L.model.fibre τ) :=
  L.isCompact_preimage_power isCompact_singleton (by
    rintro _ (rfl : _ = τ)
    exact hU)

/-- The number of independent coordinates on a fibre is unchanged. -/
theorem chart_dimension (c : Chart L.R.Space) (hc : c ∈ L.model.atlas) :
    c.p + c.q + 1 = n := by
  rw [L.atlas_eq] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  exact (L.analytic _ hk).1

end Modification.Uniformization

namespace Projective.AlgebraicFamily

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R}
    (F : AlgebraicFamily s d k) (A : CurveChart s)
    {B : Modification (bundle A.U d) (F.equations A).zeroLocus parameter (n + 1)}
    (L : B.Uniformization)

/-- The uniformization keeps the original nonzero projective fibres
over the whole coordinate domain. -/
theorem ramified_fibre_homeomorph (τ : ℂ) (hτ : τ ≠ 0) (hU : τ ^ L.R.N ∈ A.U) :
    ∃ e : L.model.fibre τ ≃ₜ F.fibre (A.away (τ ^ L.R.N)),
      ∀ x, (e x).val = point (L.map x.val).val := by
  have hb := L.fibre_bij (contMDiff_parameter A.U d).continuous hτ
  have hn : τ ^ L.R.N ≠ 0 := pow_ne_zero _ hτ
  let g : L.model.fibre τ → F.fibre (A.away (τ ^ L.R.N)) := fun x =>
    ⟨point (L.map x.val).val, by
      have hx : parameter (L.map x.val).val = τ ^ L.R.N := hb.mapsTo x.property
      apply (F.mem_fibre_iff A hU hn _).mpr
      have he : (⟨(τ ^ L.R.N, point (L.map x.val).val), hU⟩ : bundle A.U d) =
          (L.map x.val).val := Subtype.ext (Prod.ext hx.symm rfl)
      rw [he]
      exact (L.map x.val).property⟩
  have hcont : Continuous g := by
    apply Continuous.subtype_mk
    exact (continuous_point A.U d).comp
      (continuous_subtypeVal.comp (L.continuous_map.comp continuous_subtypeVal))
  have hbij : Function.Bijective g := by
    constructor
    · intro x y he
      have hx : parameter (L.map x.val).val = τ ^ L.R.N := hb.mapsTo x.property
      have hy : parameter (L.map y.val).val = τ ^ L.R.N := hb.mapsTo y.property
      exact Subtype.ext (hb.injOn x.property y.property
        (Subtype.ext (Subtype.ext (Prod.ext (hx.trans hy.symm) (congrArg Subtype.val he)))))
    · intro P
      let y : (F.equations A).zeroLocus :=
        ⟨⟨(τ ^ L.R.N, P.val), hU⟩, (F.mem_fibre_iff A hU hn _).mp P.property⟩
      obtain ⟨x, hx, he⟩ := hb.surjOn (show parameter y.val = τ ^ L.R.N from rfl)
      exact ⟨⟨x, hx⟩, Subtype.ext (congrArg (fun z => point z.val) he)⟩
  have : CompactSpace (L.model.fibre τ) :=
    isCompact_iff_compactSpace.mp (L.isCompact_fibre_power hU)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij) hcont,
    fun _ => rfl⟩

theorem isConnected_ramified_fibre (hconn : ∀ q, IsConnected (F.fibre q))
    (τ : ℂ) (hτ : τ ≠ 0) (hU : τ ^ L.R.N ∈ A.U) : IsConnected (L.model.fibre τ) := by
  obtain ⟨e, -⟩ := F.ramified_fibre_homeomorph A L τ hτ hU
  exact isConnected_iff_connectedSpace.mpr
    (e.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp (hconn _)))

/-- The smoothness, dimension and connectedness assumptions of the
original algebraic family give the full analytic reduction used in the
Skoda estimate. The degree is positive and common to all charts. The
model carries a centred atlas with product equation and crossing locus
given by simultaneous vanishing of two coordinates. -/
theorem exists_ramified_model
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hconn : ∀ q, IsConnected (F.fibre q)) :
    ∃ B : Modification (bundle A.U d) (F.equations A).zeroLocus parameter (n + 1),
      ∃ L : B.Uniformization, Continuous L.map ∧
        (∀ x, parameter (L.map x).val = L.model.π x ^ L.R.N) ∧
        (∀ K : Set ℂ, IsCompact K → MapsTo (fun τ : ℂ => τ ^ L.R.N) K A.U →
          IsCompact (L.model.π ⁻¹' K)) ∧
        ∀ τ : ℂ, τ ≠ 0 → τ ^ L.R.N ∈ A.U →
          ∃ e : L.model.fibre τ ≃ₜ F.fibre (A.away (τ ^ L.R.N)),
            ∀ x, (e x).val = point (L.map x.val).val := by
  let D := F.equations A
  have hd := F.add_one_le_ambient A hs hr hconn
  have hj := F.jacobianCondition_of_smooth A (Nat.add_sub_of_le hd) hs hr
  obtain ⟨J, hJ, hreg, had⟩ := D.exists_ideal hj
  have hreg' : J.support \ {x | parameter x = 0} ⊆ J.regularLocus := by
    rw [hJ]
    exact hreg
  have had' : HasAdaptedCharts (ContinuousLinearEquiv.refl ℂ (Vec d))
      (J.support \ {x | parameter x = 0}) (d - (n + 1)) := by
    rw [hJ]
    exact had
  have hB := exists_modification _ (contMDiff_parameter A.U d) J hreg' had'
  rw [hJ, Nat.sub_sub_self hd] at hB
  obtain ⟨B⟩ := hB
  have hc : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      IsPreconnected ((fun y : D.zeroLocus => parameter y.val) ⁻¹' {t}) :=
    (F.eventually_isConnected_fibre A 1 Nat.one_pos hconn).mono fun _ h => h.isPreconnected
  have ht := (contMDiff_parameter A.U d).continuous
  obtain ⟨L, -⟩ := B.uniformize ht (D.fsFamily_proper 1 Nat.one_pos A.zero) hc
    (fun _ => univ) (fun _ _ => 0) (fun _ _ => ⟨univ_mem, continuousOn_const⟩)
  exact ⟨B, L, L.continuous_map, L.equation ht, fun _ => L.isCompact_preimage_power,
    F.ramified_fibre_homeomorph A L⟩

end Projective.AlgebraicFamily

end UniformSkoda.Reduction
