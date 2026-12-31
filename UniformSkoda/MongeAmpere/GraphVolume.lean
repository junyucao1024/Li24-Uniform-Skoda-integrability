module

public import UniformSkoda.MongeAmpere.GraphChart
public import UniformSkoda.MongeAmpere.SmoothVolume

/-!
# Formula (2) gives a smooth positive density

The normalization is the inverse of the total mass of the raw volume.
On each chart the independent variables are reindexed isometrically
in real and imaginary coordinates, so the multiplier is the same
on every open piece.
-/

public section
noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff ENNReal
open UniformSkoda.MongeAmpere

namespace UniformSkoda.GraphChart

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : AnalyticManifold.{u} ℂ E} {S : Set M} {t : M → ℂ} {n : ℕ} {s : ℂ}
  (D : GraphChart M S t n s)
  {X : Type w} [TopologicalSpace X] {ι : X → S} {e : OpenPartialHomeomorph X (Space n)}

open MeasureTheory

variable {D} [MeasurableSpace S] [BorelSpace S] [MeasurableSpace X] [BorelSpace X]
  {Ω : CanonicalForm M S t (n + 1)} {ν : Measure S} {μ : Measure X}

theorem Represents.raw (ha : D.Represents ι e)
    (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) (hv : Ω.IsVolumeAt s ν)
    {W : Set X} (hw : MeasurableSet W) (hW : W ⊆ e.source) :
    ν (ι '' W) =
      ∫⁻ z in e '' W, ENNReal.ofReal (‖D.relative Ω (independent D.dim z)‖ ^ 2) := by
  let c := D.toVolumeChart Ω
  have hc : c ∈ range fun C : GraphChart M S t n s => C.toVolumeChart Ω := mem_range_self D
  have hV := chart_image_measurable e hw hW
  have hm := (cart n).toHomeomorph.measurableEmbedding
  have hmc : MeasurableSet (cart n '' (e '' W)) := hm.measurableSet_image' hV
  have hs : cart n '' (e '' W) ⊆ c.U := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := (e.mapsTo.mono_left hW).image_subset hz
    rw [ha.1] at hz'
    exact hz'
  have hi : ι '' W = c.map '' (cart n '' (e '' W)) := by
    rw [ha.image hW]
    simp only [← image_comp]
    rfl
  rw [hi, ((Ω.isVolumeAt_iff ht).mp hv).measure_image hc hmc hs]
  exact ((volume_preserving_cart n).setLIntegral_comp_emb hm c.density _).symm

theorem Represents.canonical (ha : D.Represents ι e)
    (ht : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω t) (hv : Ω.IsVolumeAt s ν)
    (hp : 0 < ν univ) (hf : ν univ < ⊤) (hi : MeasurableEmbedding ι)
    (hμ : μ.map ι = normalizedMeasure ν) : CanonicalDensity e μ := by
  let b := (ν univ)⁻¹
  have hb : 0 < b.toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hf.ne)
    (ENNReal.inv_ne_top.mpr hp.ne')
  refine ⟨b.toReal, hb, D.relative Ω ∘ independent D.dim, ?_, ?_⟩
  · intro z hz
    rw [ha.1] at hz
    exact ⟨(D.analyticAt_relative Ω hz).comp ((independent D.dim).analyticAt z),
      D.relative_ne Ω hz⟩
  intro W hw hW
  have heq : μ W = (μ.map ι) (ι '' W) := by rw [hi.map_apply, preimage_image_eq _ hi.injective]
  rw [heq, hμ, normalizedMeasure, smul_apply, smul_eq_mul, ha.raw ht hv hw hW]
  simp only [Function.comp_apply, ENNReal.ofReal_mul hb.le,
    ENNReal.ofReal_toReal (show b ≠ ⊤ from ENNReal.inv_ne_top.mpr hp.ne')]
  exact (lintegral_const_mul' b _ (ENNReal.inv_ne_top.mpr hp.ne')).symm

end UniformSkoda.GraphChart
