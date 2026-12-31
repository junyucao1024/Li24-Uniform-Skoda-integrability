module

public import UniformSkoda.Reduction.RamifiedFamily
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The whole punctured family after the finite base change

The relative homeomorphism over the punctured chart follows from
properness over every compact subset of the new base. This also checks
that the nonzero fibre identifications vary continuously with the
parameter.
-/

public section
noncomputable section

open Set Filter Topology KaehlerDifferential

namespace UniformSkoda.Reduction.Projective.AlgebraicFamily

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k n : ℕ}
    (F : AlgebraicFamily s d k) (A : CurveChart s)

/-- The complex points of the original projective family pulled back
by the power map `τ ↦ τ ^ N`, away from the missing point. -/
@[expose] def puncturedBaseChange (N : ℕ) : Set (ℂ × Point d) :=
  {x | x.1 ≠ 0 ∧ x.1 ^ N ∈ A.U ∧ x.2 ∈ F.fibre (A.away (x.1 ^ N))}

variable {B : Modification (bundle A.U d) (F.equations A).zeroLocus parameter (n + 1)}
    (L : B.Uniformization)

/-- The parameter and the original projective coordinates together. -/
@[expose] def mapPunctured (x : {x // L.model.π x ≠ 0}) :
    F.puncturedBaseChange A L.R.N :=
  ⟨(L.model.π x.val, point (L.map x.val).val), by
    have h := L.equation (contMDiff_parameter A.U d).continuous x.val
    have ht : L.model.π x.val ^ L.R.N ∈ A.U := h ▸ parameter_mem (L.map x.val).val
    refine ⟨x.property, ht, ?_⟩
    apply (F.mem_fibre_iff A ht (pow_ne_zero _ x.property) _).mpr
    have he : (⟨(L.model.π x.val ^ L.R.N, point (L.map x.val).val), ht⟩ : bundle A.U d) =
        (L.map x.val).val := Subtype.ext (Prod.ext h.symm rfl)
    rw [he]
    exact (L.map x.val).property⟩

theorem continuous_mapPunctured : Continuous (F.mapPunctured A L) := by
  apply Continuous.subtype_mk
  exact (L.model.continuous.comp continuous_subtypeVal).prodMk
    ((continuous_point A.U d).comp
      (continuous_subtypeVal.comp (L.continuous_map.comp continuous_subtypeVal)))

theorem bijective_mapPunctured : Function.Bijective (F.mapPunctured A L) := by
  constructor
  · intro x y hxy
    have he := congrArg Subtype.val hxy
    have hτ : L.model.π x.val = L.model.π y.val := congrArg Prod.fst he
    have hu : L.model.π x.val ^ L.R.N ∈ A.U := (F.mapPunctured A L x).property.2.1
    obtain ⟨e, he'⟩ := F.ramified_fibre_homeomorph A L (L.model.π x.val) x.property hu
    let u : L.model.fibre (L.model.π x.val) := ⟨x.val, rfl⟩
    let v : L.model.fibre (L.model.π x.val) := ⟨y.val, hτ.symm⟩
    have hev : e u = e v := by
      apply Subtype.ext
      rw [he', he']
      have he'' := congrArg Prod.snd he
      exact he''
    have huv := congrArg Subtype.val (e.injective hev)
    exact Subtype.ext huv
  · rintro ⟨⟨τ, P⟩, hτ, hU, hP⟩
    obtain ⟨e, he⟩ := F.ramified_fibre_homeomorph A L τ hτ hU
    obtain ⟨x, hx⟩ := e.surjective ⟨P, hP⟩
    have h : L.model.π x.val = τ := x.property
    exact ⟨⟨x.val, h.symm ▸ hτ⟩,
      Subtype.ext (Prod.ext h ((he x).symm.trans (congrArg Subtype.val hx)))⟩

/-- Projection to the punctured base of a compact subset is compact
and stays away from zero. Its preimage in the uniformization is compact
by the power base change construction. -/
theorem proper_mapPunctured : IsProperMap (F.mapPunctured A L) := by
  have hc := F.continuous_mapPunctured A L
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, ?_⟩
  intro K hK
  let T : F.puncturedBaseChange A L.R.N → ℂ := fun y => y.val.1
  have hT : Continuous T := continuous_fst.comp continuous_subtypeVal
  have hU : MapsTo (fun τ : ℂ => τ ^ L.R.N) (T '' K) A.U := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property.2.1
  have hpre := L.isCompact_preimage_power (hK.image hT) hU
  have hrange : L.model.π ⁻¹' (T '' K) ⊆ range
      (Subtype.val : {x // L.model.π x ≠ 0} → L.R.Space) := by
    rintro x ⟨y, _, hy⟩
    exact ⟨⟨x, hy ▸ (show T y ≠ 0 from y.property.1)⟩, rfl⟩
  have h := (IsInducing.subtypeVal (t := {x | L.model.π x ≠ 0})).isCompact_preimage' hpre hrange
  exact h.of_isClosed_subset (hK.isClosed.preimage hc)
    (fun x hx => ⟨F.mapPunctured A L x, hx, rfl⟩)

/-- This identifies the entire punctured family, including its topology
in the varying parameter. -/
def puncturedHomeomorph :
    {x // L.model.π x ≠ 0} ≃ₜ F.puncturedBaseChange A L.R.N :=
  IsHomeomorph.homeomorph _ (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨F.continuous_mapPunctured A L, (F.proper_mapPunctured A L).isClosedMap,
      F.bijective_mapPunctured A L⟩)

@[simp]
theorem puncturedHomeomorph_apply (x : {x // L.model.π x ≠ 0}) :
    (F.puncturedHomeomorph A L x).val =
      (L.model.π x.val, point (L.map x.val).val) := by rfl

theorem ramified_punctured_homeomorph :
    ∃ e : {x // L.model.π x ≠ 0} ≃ₜ F.puncturedBaseChange A L.R.N,
      ∀ x, (e x).val = (L.model.π x.val, point (L.map x.val).val) :=
  ⟨F.puncturedHomeomorph A L, F.puncturedHomeomorph_apply A L⟩

/-- Direct version from an algebraic presentation. -/
theorem exists_ramified_punctured_model
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hconn : ∀ q, IsConnected (F.fibre q)) :
    ∃ B : Modification (bundle A.U d) (F.equations A).zeroLocus parameter (n + 1),
      ∃ L : B.Uniformization, ∃ e : {x // L.model.π x ≠ 0} ≃ₜ F.puncturedBaseChange A L.R.N,
        (∀ x, (e x).val = (L.model.π x.val, point (L.map x.val).val)) ∧
        (∀ K : Set ℂ, IsCompact K → MapsTo (fun τ : ℂ => τ ^ L.R.N) K A.U →
          IsCompact (L.model.π ⁻¹' K)) := by
  obtain ⟨B, L, _, _, hp, _⟩ := F.exists_ramified_model A hs hr hconn
  exact ⟨B, L, F.puncturedHomeomorph A L, F.puncturedHomeomorph_apply A L, hp⟩

end UniformSkoda.Reduction.Projective.AlgebraicFamily
