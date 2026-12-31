module

public import UniformSkoda.MongeAmpere.GraphAdapted
public import UniformSkoda.MongeAmpere.GraphVolume

/-!
# From graph volumes to a genuine Kähler manifold

The atlas is constructed on the prescribed topological space and the
equation is solved for the prescribed probability measure. The analytic
data are outputs. They are not hypotheses of the family estimate.
-/

public section
noncomputable section

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff
open UniformSkoda.Reduction UniformSkoda.Reduction.Projective

namespace UniformSkoda.MongeAmpere

variable {d n m : ℕ} {t : ℂ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {j : X → Point d} {μ : Measure X}

/-- A covering by holomorphic coordinates with the relative volume
form written on the fibre. -/
@[expose] def VolumeAtlas (n : ℕ) (j : X → Point d) (μ : Measure X) : Prop :=
  ∀ x, ∃ e : OpenPartialHomeomorph X (Space n), x ∈ e.source ∧
    Adapted j e ∧ CanonicalDensity e μ

variable [BorelSpace X] [Nonempty X]

theorem volumeAtlas_of_graphs {U : Opens ℂ} {S : Set (bundle U d)}
    [MeasurableSpace S] [BorelSpace S] {ι : X → S} (hi : IsEmbedding ι)
    (hmi : MeasurableEmbedding ι) (hr : range ι = (fun y : S => parameter y.val) ⁻¹' {t})
    (hj : ∀ x, point (ι x).val = j x)
    (B : Modification (bundle U d) S parameter (n + 1))
    (hc : ∀ y : S, parameter y.val = t →
      ∃ D : GraphChart (bundle U d) S parameter n t, y ∈ (D.f ∘ D.σ) '' D.U)
    {Ω : CanonicalForm (bundle U d) S parameter (n + 1)} {ν : Measure S}
    (hv : Ω.IsVolumeAt t ν) (hp : 0 < ν univ) (hf : ν univ < ⊤)
    (hμ : μ.map ι = normalizedMeasure ν) : VolumeAtlas n j μ := by
  intro x
  have hx : ι x ∈ range ι := mem_range_self x
  rw [hr] at hx
  obtain ⟨D, hD⟩ := hc (ι x) hx
  have ht := contMDiff_parameter U d
  obtain ⟨e, he⟩ := D.represents_chart B ht.continuous hi hr
  exact ⟨e, he.mem_source hi.injective hD, he.adapted hj, he.canonical ht hv hp hf hmi hμ⟩

omit [Nonempty X] [BorelSpace X] in
theorem VolumeAtlas.structure_on (h : VolumeAtlas n j μ) (hj : Continuous j) :
    ∃ _c : ChartedSpace (Space n) X, IsManifold 𝓘(ℂ, Space n) ω X ∧
      Compatible n j ∧ ∀ x, CanonicalDensity (chartAt (Space n) x) μ := by
  choose c hc ha hd using h
  exact ⟨charts j c hc ha, manifold hj hc ha, ⟨hj, ha⟩, hd⟩

omit [Nonempty X] in
theorem VolumeAtlas.realization [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [IsProbabilityMeasure μ] (h : VolumeAtlas n j μ) (hj : Continuous j)
    (hm : 0 < m) (ht : 0 < logLength t) :
    ∃ _c : ChartedSpace (Space n) X, ∃ _i : IsManifold 𝓘(ℂ, Space n) ω X,
      Compatible n j ∧ (∀ x, CanonicalDensity (chartAt (Space n) x) μ) ∧
      ∃ Ω : KahlerForm n X, IsFS j m t Ω ∧ ∃! φ, Kolodziej.Solves Ω μ φ := by
  obtain ⟨c, i, ha, hd⟩ := h.structure_on hj
  obtain ⟨Ω, hΩ⟩ := ha.exists_form hm ht
  exact ⟨c, i, ha, hd, Ω, hΩ, solve_canonical Ω μ hd⟩

end UniformSkoda.MongeAmpere
