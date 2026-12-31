module

public import UniformSkoda.Algebraic
public import UniformSkoda.Forms.Disc
import UniformSkoda.Skoda.MeasurableWeight

/-!
# The inequality on the original complex projective fibres

Li, §1. The normalized measure of the form is pushed to projective
space, where it is supported on the zero set of the original equations
over the specified complex point of the punctured curve. Both the disc
test for PSH functions and the integral concern this same projective set.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace UniformSkoda.Reduction.Projective

variable {d : ℕ}

/-- A singular potential on the projective set `K` is upper semicontinuous
with supremum zero. In affine homogeneous coordinates its sum with the
rescaled Fubini–Study potential satisfies the circle submean inequality
on every holomorphic disc. The sections represent the `m`-th power of
the polarization. Values of `u` outside `K` are immaterial. -/
@[expose] def Normalized (K : Set (Point d)) (m : ℕ) (t : ℂ) (u : Point d → EReal) : Prop :=
  UpperSemicontinuousOn u K ∧ sSup (u '' K) = 0 ∧
  ∀ U : Set ℂ, IsOpen U → ∀ g : ℂ → Point d, MapsTo g U K →
    ∀ v : ℂ → Vec d, DifferentiableOn ℂ v U →
      (∀ z ∈ U, ∃ h : v z ≠ 0, Projectivization.mk ℂ (v z) h = g z) →
      ∀ i, (∀ z ∈ U, v z i = 1) →
        CircleSubmeanOn (fun z => u (g z) +
          ((fsPotential m (v z) / logLength t : ℝ) : EReal)) U

private theorem lintegral_project {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {p : Y → Point d} {S : Set Y} {K : Set (Point d)} {u : Point d → EReal} (α : ℝ)
    (hp : Measurable p) (hK : MeasurableSet K) (hm : MapsTo p S K)
    (hs : μ Sᶜ = 0) (hu : UpperSemicontinuousOn u K) :
    (∫⁻ x in K, Skoda.exponentialWeight α (u x) ∂μ.map p) =
      ∫⁻ y in S, Skoda.exponentialWeight α (u (p y)) ∂μ := by
  have hae : ∀ᵐ y ∂μ, y ∈ S := ae_iff.mpr hs
  rw [← lintegral_indicator hK, lintegral_map (Skoda.measurable_indicator_exponentialWeight hK hu α)
    hp, Measure.restrict_eq_self_of_ae_mem hae]
  exact lintegral_congr_ae (hae.mono fun _ hy => indicator_of_mem (hm hy) _)

namespace AlgebraicFamily

variable {R : Type*} [CommRing R] [Algebra ℂ R] {s : R} {k c n : ℕ}
  (F : AlgebraicFamily s d k) (A : CurveChart s) (m : ℕ) (hm : 0 < m)
  {t : ℂ} (ht : t ∈ A.U) (hn : t ≠ 0)

theorem continuous_project : Continuous (F.project A) :=
  (continuous_point _ _).comp continuous_subtypeVal

include ht hn

theorem project_image :
    F.project A '' ((F.equations A).fsFamily m hm).fibre t = F.fibre (A.away t) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    apply (F.mem_fibre_iff A ht hn _).mpr
    have he : (⟨(t, F.project A x), ht⟩ : bundle A.U d) = x.val :=
      Subtype.ext (Prod.ext (show parameter x.val = t from hx).symm rfl)
    exact he.symm ▸ x.property
  · intro x hx
    exact ⟨⟨⟨(t, x), ht⟩, (F.mem_fibre_iff A ht hn _).mp hx⟩, rfl, rfl⟩

/-- Compactness and Borel measurability are for the original projective
zero set, independent of the choice of homogeneous representatives. -/
theorem isCompact_fibre : IsCompact (F.fibre (A.away t)) := by
  rw [← F.project_image A 1 zero_lt_one ht hn]
  exact ((F.equations A).fsFamily_isCompact_preimage 1 zero_lt_one isCompact_singleton
    (singleton_subset_iff.mpr ht)).image (F.continuous_project A)

theorem normalized_project {u : Point d → EReal}
    (hu : Normalized (F.fibre (A.away t)) m t u) :
    ((F.equations A).fsFamily m hm).Normalized t (u ∘ F.project A) := by
  have he := F.project_image A m hm ht hn
  have hmap := mapsTo_iff_image_subset.mpr he.le
  apply FSFamily.DiscNormalized.normalized
  refine ⟨hu.1.comp (F.continuous_project A).continuousOn hmap, ?_, ?_⟩
  · rw [image_comp, he]
    exact hu.2.1
  · intro U hU g _ hg v hv i hi
    exact hu.2.2 U hU (F.project A ∘ g) (hmap.comp hg) v hv.1 hv.2 i hi

omit ht hn in
include hm in
/-- Push a uniform estimate on the analytic family to projective space.
Only the values of the potential along the fibre are used. -/
theorem Trivialization.projective_of_estimate {F : AlgebraicFamily s d k}
    (η : F.Trivialization (n + 1))
    (hest : (η.analyticForm A).Estimate ((F.equations A).fsFamily m hm)) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
      ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.U ∧
        IsProbabilityMeasure (η.measure A t) ∧
        η.measure A t (F.fibre (A.away t))ᶜ = 0 ∧
        ∀ u : Point d → EReal, Normalized (F.fibre (A.away t)) m t u →
          (∫⁻ x in F.fibre (A.away t), Skoda.exponentialWeight α (u x) ∂η.measure A t) ≤
            ENNReal.ofReal C := by
  obtain ⟨δ, α, C, hδ, hα, hC, h⟩ := hest
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp A.U.isOpen 0 A.zero
  refine ⟨min (min δ ε) 1, α, C, lt_min (lt_min hδ hε) zero_lt_one, hα, hC, ?_⟩
  intro t ht ht'
  obtain ⟨htδ, htε⟩ := lt_min_iff.mp (lt_min_iff.mp ht').1
  have htU : t ∈ A.U := he (mem_ball_zero_iff.mpr htε)
  have ht0 := norm_pos_iff.mp ht
  have hp := (F.continuous_project A).measurable
  have hK := (F.isCompact_fibre A htU ht0).measurableSet
  have hm' := mapsTo_iff_image_subset.mpr (F.project_image A m hm htU ht0).le
  obtain ⟨_, _, _, hprob, hnull, hb⟩ := h t ht htδ
  change IsProbabilityMeasure ((η.analyticForm A).probability t) at hprob
  refine ⟨htU, ⟨?_⟩, ?_, ?_⟩
  · rw [measure, Measure.map_apply hp MeasurableSet.univ, preimage_univ, measure_univ]
  · rw [measure, Measure.map_apply hp hK.compl]
    refine measure_mono_null ?_ hnull
    intro x hx hx'
    exact hx (hm' hx')
  · intro u hu
    exact (lintegral_project α hp hK hm' hnull hu.1).trans_le
      (hb _ (F.normalized_project A m hm htU ht0 hu))

omit ht hn in
include hm in
/-- For an algebraic trivialization we obtain the estimate with no
auxiliary extension of a potential off its projective fibre. -/
theorem Trivialization.projective_estimate {F : AlgebraicFamily s d k}
    (η : F.Trivialization (n + 1)) (hd : d - c = n + 1) (hs : F.Submersive c)
    (hc : ∀ q, IsConnected (F.fibre q)) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧
      ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ → t ∈ A.U ∧
        IsProbabilityMeasure (η.measure A t) ∧
        η.measure A t (F.fibre (A.away t))ᶜ = 0 ∧
        ∀ u : Point d → EReal, Normalized (F.fibre (A.away t)) m t u →
          (∫⁻ x in F.fibre (A.away t), Skoda.exponentialWeight α (u x) ∂η.measure A t) ≤
            ENNReal.ofReal C :=
  η.projective_of_estimate A m hm (η.estimate A m hm hd hs hc)

end AlgebraicFamily
end UniformSkoda.Reduction.Projective
