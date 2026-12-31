module

public import UniformSkoda.MongeAmpere.Family
public import UniformSkoda.MongeAmpere.Intrinsic
public import UniformSkoda.Intrinsic.Volume
public import UniformSkoda.Intrinsic.DiscPsh

/-!
# The holomorphic volume atlas on the given complex fibre

Read the intrinsic graph test in the coordinates of a single projective
immersion. Its pushforward has the same mass. The atlas supplied by
the homogeneous equations therefore realizes precisely the given
normalized volume on the original space of points.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set
open UniformSkoda.ProjectiveScheme UniformSkoda.Reduction UniformSkoda.Reduction.Projective
open scoped Topology ENNReal

namespace UniformSkoda.Punctured.ComplexFibre
attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] [Algebra ℂ R] {p : ComplexPoint R}
    {Z : Scheme.{0}} {π : Z ⟶ (curve p).toScheme} {s : R} {d n : ℕ}
    (e : Z ⟶ Space ℂ d) (he : e ≫ projection ℂ d = complexBase π)
    [IsProper π] [IsImmersion e] [SmoothOfRelativeDimension n π] [Algebra.Smooth ℂ R]

theorem eventually_atlas (A : CurveChart s) (hA : A.chart 0 = p)
    (hc : ∀ q, q ≠ p → ConnectedFibre π q) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ (η : GlobalGenerator (complexBase π) (n + 1))
      (ν : Measure (ComplexFibre π (A.chart t))), RawVolume A η t ν →
      0 < ν univ → ν univ < ∞ →
      MongeAmpere.VolumeAtlas n (toProjective e he) (normalizedMeasure ν) := by
  have hs : p s = 0 := hA ▸ A.parameter _ A.zero
  have : SmoothOfRelativeDimension n (family (graph π e he)) := by
    rw [family_graph]
    infer_instance
  have hc' (q) (hq : q ≠ p) : IsConnected (fibre (graph π e he) q) := by
    rw [fibre_graph]
    exact (hc q hq).projective e he
  filter_upwards [Punctured.eventually_regular (n := n) (graph π e he) A hA hc',
    mem_nhdsWithin_of_mem_nhds (A.chart.open_source.mem_nhds A.zero), self_mem_nhdsWithin]
    with t h ht hn η ν hv hp hf
  have hq : A.chart t ≠ p := by
    rw [← hA]
    exact fun h => hn (A.chart.injOn ht A.zero h)
  have : ConnectedSpace (ComplexFibre π (A.chart t)) := hc _ hq
  have hk := measurableEmbedding_toGraph e he hs ht hn
  have heq : ν.map (toGraph e he A t) univ = ν univ := by rw [hk.map_apply, preimage_univ]
  have hv' := (rawVolume_iff_volume e he hs ht hn).mp hv
  refine h.2 _ _ hv' (heq.symm ▸ hp) (heq.symm ▸ hf)
    (toProjective (q := A.chart t) e he) (isEmbedding_toProjective e he)
    ((range_toProjective e he).trans (fibre_graph π e he _).symm) _ ?_
  rw [Paper.projectVolume, ← normalizedMeasure_map hk.measurable.aemeasurable,
    Measure.map_map measurable_snd hk.measurable]
  rfl

end UniformSkoda.Punctured.ComplexFibre
