module

public import UniformSkoda.Snc.Uniform
public import UniformSkoda.ScaleAverageCover

/-!
# Li's Theorem 2.9 from lower points on all logarithmic slices

The disc tests on the original space are preserved throughout the
argument. The lower points may be supplied by the integration by
parts and propagation argument in §§2.1–2.4. Equations (1) and (4)
then give the same finite-cover conclusion as in §2.6.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace UniformSkoda.Snc

/-- Li §§2.5–2.6. A lower point on each interior slice, uniformly
for all small parameters and normalized potentials in each fixed
chart, suffices for the finite-cover theorem. -/
theorem theorem_2_9_cover_of_slices
    {E X I ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [Fintype I] {d : ℕ}
    (S : Family E X I d)
    (hslice : ∀ c ∈ S.model.atlas, ∃ H : ℝ, 0 ≤ H ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.Normalized t u →
        ∀ r, Inside (c.length t) r → SlicePoint (u ∘ c.lift t) r (-H))
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0) (μ : ℂ → Measure X)
    (s : Finset ι) (P : ι → S.Polydisc)
    (hV : ∀ i ∈ s, ∃ V ∈ S.frames, MapsTo (P i).map (closedBall 0 1) V.domain)
    (U : ι → ℂ → Set X)
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.fibre t ⊆ ⋃ i ∈ s, U i t)
    (hμ : ∀ i ∈ s, ∃ R C : ℝ, 0 < R ∧ R < 1 ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in S.fibre t ∩ U i t, f x ∂μ t) ≤
          ENNReal.ofReal (C / logLength t ^ S.exponent a) *
            ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / (P i).a) z‖ ≤ R ∧
              (P i).map (cartesianFibre (t / (P i).a) z) ∈ U i t},
              independentWeight (t / (P i).a) (a ∘ (P i).label) z * polarDensity z *
                f ((P i).map (cartesianFibre (t / (P i).a) z))) :
    ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∀ u : X → EReal, S.Normalized t u →
        (∫⁻ x in S.fibre t, Skoda.exponentialWeight α (u x) ∂μ t) ≤ ENNReal.ofReal A := by
  have : Nonempty I := ⟨hz.choose⟩
  choose V hv hm using fun i : s => hV i.val i.property
  let c : s → Chart X := fun i => (P i.val).toChart (V i) (hm i)
  have hc : ∀ i ∈ Finset.univ, c i ∈ S.model.atlas :=
    fun i _ => (P i.val).mem_atlas (hv i) (hm i)
  have hcover : ∀ᶠ t in 𝓝[≠] (0 : ℂ), S.model.fibre t ⊆ ⋃ i ∈ Finset.univ, U (i : s).val t := by
    filter_upwards [hcov] with t ht
    intro y hy
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (ht hy)
    exact mem_iUnion₂.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, hiy⟩
  refine S.model.uniform_cover_of_slices (N := S.Normalized)
    (fun ht hu => hu.model ht) hslice (S.components.orders ha)
    Finset.univ c hc (fun i => U i.val) hcover ?_
  intro i _
  unfold c
  rw [(P i.val).weights_eq (hv i) (hm i), S.exponent_eq]
  exact hμ i.val i.property

end UniformSkoda.Snc
