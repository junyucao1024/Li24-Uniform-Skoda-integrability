module

public import UniformSkoda.MongeAmpere.Realization
public import UniformSkoda.Paper.Estimate
import UniformSkoda.Reduction.RamifiedFamily

/-!
# The volume atlas from the original homogeneous equations

Use the same smooth modification and graph covering as in the proof
of (2). The analytic models of the fixed fibre are outputs of the
argument. The conclusion is stable under identification of the fibre
with the complex points of the given scheme.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory KaehlerDifferential
open scoped ENNReal
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda

/-- The projective probability gives a volume atlas in any embedded
copy of its fibre, including the original scheme's complex points. -/
@[expose] def MongeAmpere.Regular {d : ℕ} (n : ℕ) (K : Set (Point d))
    (μ : Measure (Point d)) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (j : X → Point d), IsEmbedding j → range j = K →
    ∀ ρ : Measure X, ρ.map j = μ → MongeAmpere.VolumeAtlas n j ρ

namespace Paper

open MongeAmpere

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {d k n : ℕ}
    (A : CurveChart s) (F : AlgebraicFamily s d k) {t : ℂ}

private theorem inclusion {X : Type} [TopologicalSpace X] {j : X → Point d}
    (ht : t ∈ A.U) (hn : t ≠ 0) (hj : IsEmbedding j) (hr : range j = F.fibre (A.away t)) :
    ∃ ι : X → (F.equations A).zeroLocus, IsEmbedding ι ∧
      range ι = (fun y => parameter y.val) ⁻¹' {t} ∧ embed A F ∘ ι = Prod.mk t ∘ j := by
  let ι (x : X) : (F.equations A).zeroLocus :=
    ⟨⟨(t, j x), ht⟩, (F.mem_fibre_iff A ht hn _).mp (hr ▸ mem_range_self x)⟩
  have hc : Continuous ι := ((continuous_const.prodMk hj.continuous).subtype_mk _).subtype_mk _
  have he : Continuous (embed A F) := continuous_subtypeVal.comp continuous_subtypeVal
  refine ⟨ι, IsEmbedding.of_comp hc he ((isEmbedding_prodMkRight t).comp hj), ?_, rfl⟩
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    rfl
  intro y hy
  have hy' := (preimage_fibre A F hn).symm ▸ hy
  have hp : point y.val ∈ F.fibre (A.away t) := hy'.2
  rw [← hr] at hp
  obtain ⟨x, hx⟩ := hp
  exact ⟨x, (measurableEmbedding_embed A F).injective (Prod.ext (Eq.symm hy) hx)⟩

theorem eventually_regular
    (hs : ∀ i, Algebra.Smooth (Localization.Away s) (patchRing F.polynomial i))
    (hr : ∀ i (q : ComplexPoint (patchRing F.polynomial i)),
      Module.rankAtStalk Ω[patchRing F.polynomial i⁄Localization.Away s] q.prime = n)
    (hc : ∀ q, IsConnected (F.fibre q)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ (η : F.Trivialization (n + 1)) (ν : Measure (ℂ × Point d)),
      VolumeAt A η t (A.away t) ν → 0 < ν univ → ν univ < ∞ →
      Regular n (F.fibre (A.away t)) (projectVolume ν) := by
  obtain ⟨B, L, -⟩ := F.exists_ramified_model A hs hr hc
  filter_upwards [L.graph_cover (contMDiff_parameter A.U d),
    mem_nhdsWithin_of_mem_nhds (A.U.isOpen.mem_nhds A.zero), self_mem_nhdsWithin]
    with t hcov ht hn η ν hv hp hf X _ _ _ _ j hj hK ρ hρ
  obtain ⟨ι, hi, hrange, he⟩ := inclusion A F ht hn hj hK
  have hc' := (contMDiff_parameter A.U d).continuous.comp
    (continuous_subtypeVal (p := fun x => x ∈ (F.equations A).zeroLocus))
  have hmi := hi.measurableEmbedding (by rw [hrange]; exact
    (isClosed_singleton.preimage hc').measurableSet)
  let k := embed A F
  have hk := measurableEmbedding_embed A F
  have heq : (ν.comap k).map k = ν := by
    rw [hk.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr
      (measure_mono_null (compl_subset_compl.mpr (fibre_subset A F ht hn)) hv.1))
  have hmass : (ν.comap k) univ = ν univ := by
    have hk' : MeasurableEmbedding k := hk
    have h := congrArg (fun μ => μ univ) heq
    change ((ν.comap k).map k) univ = ν univ at h
    rwa [hk'.map_apply, preimage_univ] at h
  have hv' := (volumeAt_map_iff A η hn (ν.comap k)).mp (heq.symm ▸ hv)
  refine volumeAtlas_of_graphs hi hmi hrange (fun x => congrArg Prod.snd (congrFun he x))
    B hcov hv' (hmass.symm ▸ hp) (hmass.symm ▸ hf) ?_
  have hmk : Measurable (Prod.mk t : Point d → ℂ × Point d) := measurable_const.prodMk measurable_id
  apply hk.map_injective
  rw [normalizedMeasure_map hk.measurable.aemeasurable, heq,
    Measure.map_map hk.measurable hmi.measurable, he,
    ← Measure.map_map hmk hj.continuous.measurable, hρ,
    projectVolume, Measure.map_map hmk measurable_snd]
  refine Eq.trans ?_ Measure.map_id
  apply Measure.map_congr
  have hae : ∀ᵐ y ∂normalizedMeasure ν, y ∈ {t} ×ˢ F.fibre (A.away t) :=
    ae_iff.mpr (normalizedMeasure_null hv.1)
  filter_upwards [hae] with y hy
  exact Prod.ext (Eq.symm hy.1) rfl

end Paper
end UniformSkoda
